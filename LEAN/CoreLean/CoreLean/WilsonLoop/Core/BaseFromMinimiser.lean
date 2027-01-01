module

public import CoreLean.WilsonLoop.Core.BaseCurrentLayers
public import CoreLean.WilsonLoop.Core.BaseFormSetting
public import CoreLean.WilsonLoop.Core.ChainBaseMinimiser
public import CoreLean.WilsonLoop.Core.FlowBaseExtend

/-!
# A pair with an explicit form over its base is a base of the flow

Core, `def:chain-base`(iii), `lem:root-base`, `lem:reference-field`(ii): a pair satisfies the explicit conditions of its label, and it is a base in the sense of the minimisers.  The first property gives the bounds of the form, the second one that the pair is the transform of the minimiser of its averages.  Together they give a base of
`lem:collar-flow`, and its constant is a multiple of the numbers of the reference field and of the form.  The constants of the base of the pair do not enter it.

## Main statements

* `LocalisedSetting.onSupport`: the setting with a smaller domain `Y'` and the same neighbourhood.
* `MinimiserConstants.IsMinimiserBase.mono_size`: the condition on the size of the sequence of domains.
* `HasSupportMovedMinimiser.exists_isFlowBase_of_isBaseForm`: **a pair with an explicit form over its base is a base of the flow**.

## References

* Core `def:chain-base`, `lem:root-base`, `prop:membership-through`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SupportField SmallFieldBlocks Blocks LatticeKappa Transports Lattices SeqDom SequenceAverages PairConcrete

/-- **The setting of a smaller support** with the same neighbourhood and the same sequences of domains (Core, `def:chain-pair`). -/
abbrev LocalisedSetting.onSupport {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} (𝔖 : LocalisedSetting he R he' R') (Y : Finset (Site S.size)) (hY : Y ⊆ 𝔖.Y) : LocalisedSetting he R he' R' :=
  ⟨𝔖.D, 𝔖.D', Y, 𝔖.X, 𝔖.Ω_subset, fun x hx ↦ 𝔖.unitCube_subset x (hY hx)⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- A reference field is one for a smaller support. -/
theorem IsReferenceField.onSupport {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {t : ℝ} {U : SupportField G 𝔖.X} (h : IsReferenceField 𝔖 hG t U) {Y : Finset (Site S.size)} (hY : Y ⊆ 𝔖.Y) : IsReferenceField (𝔖.onSupport Y hY) hG t U where
  mem_regularFields := h.mem_regularFields
  regClass := h.regClass.mono_set (Finset.coe_subset.2 hY)
  unitGauge x hx := h.unitGauge x (hY hx)

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- A base with a sequence of domains of a large size is one for every smaller size. -/
theorem MinimiserConstants.IsMinimiserBase.mono_size {S : Scales} {ϱ ϱ' ε η : ℝ} {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)} {U W : Config N S.size} (h : K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U W) (hϱ : ϱ' ≤ ϱ) : K.IsMinimiserBase hr hG Kd S ϱ' ε η j Λ X U W := by
  obtain ⟨e, he, R, hR, D, heM₁, T, Z, V, g, u, ⟨hf, hR', hM, hs⟩, rest⟩ := h
  exact ⟨e, he, R, hR, D, heM₁, T, Z, V, g, u, ⟨hf, hR', hM, hϱ.trans hs⟩, rest⟩

/-- **A pair with an explicit form over its base is a base of the flow** (Core, `def:chain-base`(iii), `lem:root-base`, `lem:reference-field`(ii)): there are `c > 0`, `C ≥ 1` and `ϱ₀`, depending on `G` and on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property. Let `U` be a reference field with the
constant `t` in a localised setting, with its centre `Z` at the constant `ε`. Let `W` have over `U` on `X₀` an explicit form `B` with the bound `t̄`, let it be `U` on the other bonds of the neighbourhood, where `U` is given on the lattice, and let it be a base over `U` in the sense of the minimisers with the constants `ε` and `η`, `Cη ≤ ε`, on a set `X₁` which contains the cubes
of a support `T'` in `Y`, such that the bonds of `Y` outside of `T'` lie in the layer zero. If `C(t + t̄)` is at most `ε` and the radius of the flow, then `W` with the form `B`, continued by zero, is a base of `lem:collar-flow` with the constant `C(t + t̄)`. -/
theorem HasSupportMovedMinimiser.exists_isFlowBase_of_isBaseForm [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL : 28 ≤ L) (ha : K.a₀v ≤ baseRadius hr hG L) :
    ∃ c C ϱ₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {ν : FlowNumbers}, K.Fits 𝔖.D' → ϱ₀ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ (1 + ν.βd) / 2 → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (T T' : 𝔖.D'.Support K.eM₁ heM₁ K.R₂), T.sites = 𝔖.Y → T'.sites ⊆ 𝔖.Y → (∀ b ∈ bondsIn 𝔖.Y, b ∉ bondsIn T'.sites → 𝔖.D'.toDomSeq.sc b.2 = 0 ∧ 𝔖.D'.toDomSeq.sc (b.2 + unit _ b.1) = 0) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t : ℝ}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c → 𝔖.IsReferenceCentre hr hG ν U Z → 𝔖.D'.IsCentreAt hr hG 𝔖.Y K.a₀v K.a₁v Kd ε Z.data Z →
      -- the explicit form
      ∀ {e₀ : ℕ} {he₀ : e₀ ≤ S.mT} {R₀ : ℕ} [NeZero R₀] (D₀ : DomainSeq S e₀ he₀ R₀) {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {j₀ : ℕ} {X₀ : Finset (Site S.size)} {τ : ℕ → ℝ} {tb : ℝ} {V : GField G S.size} {W : Config N S.size} {B : Form1 N S.size}, EqOnBondsIn 𝔖.X V.toConfig (U.extend 1).toConfig →
      IsBaseForm G ((1 + ν.βd) / 2) Ω j₀ (S.toTorus X₀) τ (W.cast D₀.size_eq_N0) (V.toConfig.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 B) → Ω 0 = Set.univ → 0 ≤ tb → tb ≤ c → (∀ i ≤ j₀, τ i ≤ tb) → (∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x = 0 ∨ 𝔖.D.unitCube x ⊆ X₀) →
      (∀ b ∈ bondsIn 𝔖.X, b ∉ bondsIn X₀ → W b.1 b.2 = V.toConfig b.1 b.2) → (∀ x ∈ 𝔖.Y, ∀ i, InLayer D₀.toSeqDom Ω j₀ i (x.cast D₀.size_eq_N0) → 𝔖.D.toDomSeq.sc x ≤ i) →
      -- the base of the pair
      ∀ {ϱ η : ℝ} {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X₁ : Finset (Site S.size)}, ϱ₀ ≤ ϱ → 0 ≤ η → C * η ≤ ε → K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X₁ V.toConfig W → (∀ x ∈ T'.sites, 𝔖.D.unitCube x ⊆ X₁) → (∀ l ≤ j, 𝔖.D'.Ω l ⊆ Λ l) → (∀ l, j < l → 𝔖.D'.Ω l = ∅) →
      (∀ x ∈ T'.sites, 𝔖.D.toDomSeq.sc x ≤ j ∧ x ∈ Λ (𝔖.D.toDomSeq.sc x)) → C * (t + tb) ≤ ε → C * (t + tb) ≤ ν.radius →
      ∃ g₀ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, 𝔖.IsFlowBase hG ν U Z (C * (t + tb)) ⟨W, fun μ x ↦ if (μ, x) ∈ bondsIn X₀ then B μ x else 0, g₀⟩ := by
  obtain ⟨c₁, C₁, ϱ₁, hc₁, hC₁, hcrude⟩ := hS.exists_current_le_of_isMinimiserBase hK hL
  obtain ⟨c₂, C₂, ϱ₂, hc₂, hC₂, hsharp⟩ := hS.exists_current_le_of_isFlowBase hK hL
  obtain ⟨c₃, A₃, ϱ₃, hc₃, hA₃, hbase⟩ := hS.exists_isFlowBase hK
  obtain ⟨c₄, A₄, ϱ₄, hc₄, hA₄, hext⟩ := hS.exists_isFlowBase_extend hK
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hsN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (one_pos.trans_le hN)
  have hL₀ : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hra : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos (by omega)
  have hCd₁ : 1 ≤ Kd.Cd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith only [Kd.one_add_four_mul_Cd_le, hCd₁]
  have ha₁v : 0 < K.a₁v := K.a₁v_pos
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 6200 * N + C₂ * (2 * (L : ℝ) ^ 2 + 1) + 4 := ⟨_, rfl⟩
  have hC₂₀ : 0 < C₂ := one_pos.trans_le hC₂
  have hC₀₁ : 1 ≤ C₀ := by
    have h₁ : 0 ≤ C₂ * (2 * (L : ℝ) ^ 2 + 1) := by positivity
    linarith only [hC₀, hN, h₁]
  have hC₀₀ : 0 < C₀ := one_pos.trans_le hC₀₁
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = A₃ + A₄ * C₀ := ⟨_, rfl⟩
  have hA₄C : 0 ≤ A₄ * C₀ := mul_nonneg (zero_le_one.trans hA₄) hC₀₀.le
  have hC₀C : C₀ ≤ C := by linarith only [hC, hA₃, le_mul_of_one_le_left hC₀₀.le hA₄]
  have hA₃C : A₃ ≤ C := by linarith only [hC, hA₄C]
  have hA₄C' : A₄ * C₀ ≤ C := by linarith only [hC, hA₃]
  have hC₁' : 1 ≤ C := hC₀₁.trans hC₀C
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min (min c₁ c₂) (min c₃ c₄)) (min (min (c₂ / (2 * (L : ℝ) ^ 2)) (regAvgSmallConst G r L / (L : ℝ) ^ 2)) (min (1 / (512 * Real.sqrt N)) (min (c₄ / (2 * C₀)) (K.a₁v / Kd.Cd')))) := ⟨_, rfl⟩
  refine ⟨c, C, max (max ϱ₁ ϱ₂) (max ϱ₃ ϱ₄), by rw [hc]; positivity, hC₁', ?_⟩
  intro S hSL hmT e e' he he' R R' _ 𝔖 ν hfit hϱ hM hR hν₀ hν₁ hβ heM₁ T T' hTY hT' hlay ε hε hεc U Z t hU ht htc hZ hcen e₀ he₀ R₀ _ D₀ Ω j₀ X₀ τ tb V W B hV hform h0 htb htbc hτ hX hoff hlayer ϱ η j Λ X₁ hϱ' hη hηε hmin hX₁ hΛ hΛ₀ hΛs hCε hCν
  rw [hc] at hεc htc htbc
  simp only [le_min_iff] at hεc htc htbc
  simp only [max_le_iff] at hϱ hϱ'
  obtain ⟨⟨⟨hε₁, hε₂⟩, hε₃, hε₄⟩, -, -, -, hε₇⟩ := hεc
  obtain ⟨⟨⟨ht₁, ht₂⟩, ht₃, ht₄⟩, ⟨ht₅, ht₆⟩, ht₇, ht₈, -⟩ := htc
  obtain ⟨⟨⟨hb₁, hb₂⟩, hb₃, hb₄⟩, -, hb₇, hb₈, -⟩ := htbc
  have hs₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have htt : 0 ≤ t + tb := add_nonneg ht htb
  have hηε' : η ≤ ε := (le_mul_of_one_le_left hη hC₁').trans hηε
  have H := hK.minimiserHyp hfit T
  have H' := hK.minimiserHyp hfit T'
  have hRM : 2 * S.L ≤ R' * S.L ^ e' := H.two_mul_L_le
  have hUG : IsGField G (U.extend 1).toConfig := GField.isGField_toConfig (U.extend 1)
  have hVG : IsGField G V.toConfig := GField.isGField_toConfig V
  -- the data of the centre are regular with a multiple of `t`
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = 2 * ((L : ℝ) ^ 2 * t) := ⟨_, rfl⟩
  have hε'₀ : 0 ≤ ε' := by rw [hε']; positivity
  have hregs : IsRegularData hr 𝔖.D' 𝔖.Y Z.data ε' := by
    have hT : 𝔖.IsSupport K.eM₁ heM₁ K.R₂ := ⟨T, hTY⟩
    have hcol : 𝔖.D'.HasCollar 𝔖.Y := hTY ▸ H.hasCollar
    have he : Z.data.EqOnLayers 𝔖.D' 𝔖.Y (Data.averages hr (U.extend 1)) :=
      ⟨fun i hi b hb hx hy ↦ hZ.data_eq i hi b hb (Scales.mem_bondsWithin.2 ⟨hx, hy⟩)⟩
    have h₁ : (S.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r S.L := by
      rw [hSL]; exact (le_div_iff₀' hL₀).1 ht₆
    have h₂ := isRegularData_averages_extend_of_mem_regularFields hr 𝔖.D' hRM hcol 𝔖.D 𝔖.Ω_subset 𝔖.Y_subset_X hG ht h₁ hU.mem_regularFields 1
    rw [hSL, ← hε'] at h₂
    exact (DomainSeq.isRegularData_congr_of_layerBonds hfit.two_mul_L_le hcol.Ω_one_subset (hT.toSupport.isUnion_grid_one (one_le_two.trans K.two_le_eM₁)) he.layer).2 h₂
  have hε'C : ε' ≤ C₀ * (t + tb) := by
    have h₁ : ε' ≤ C₂ * (2 * (L : ℝ) ^ 2 + 1) * t := by
      have h₂ : 2 * ((L : ℝ) ^ 2 * t) ≤ C₂ * (2 * ((L : ℝ) ^ 2 * t)) := le_mul_of_one_le_left (by positivity) hC₂
      have h₃ : 0 ≤ C₂ * t := mul_nonneg hC₂₀.le ht
      rw [hε']
      linarith only [h₂, h₃]
    have h₂ : C₂ * (2 * (L : ℝ) ^ 2 + 1) ≤ C₀ := by linarith only [hC₀, hN]
    exact h₁.trans (mul_le_mul h₂ (by linarith only [htb]) ht hC₀₀.le)
  have hε'ε : ε' ≤ ε := (hε'C.trans (mul_le_mul_of_nonneg_right hC₀C htt)).trans hCε
  have hreg : IsRegularData hr 𝔖.D' 𝔖.Y Z.data ε := hregs.mono hε'ε
  -- the centre on the smaller support
  obtain ⟨Z', hcen'⟩ := DomainSeq.exists_isCentreAt (D := 𝔖.D') (hr := hr) (hG := hG) (W := T'.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε) Z.data
  have hdata : Z'.data = Z.data := hcen'.data_eq
  have hcen'' : 𝔖.D'.IsCentreAt hr hG T'.sites K.a₀v K.a₁v Kd ε Z'.data Z' := by rw [hdata]; exact hcen'
  have hregs' : IsRegularData hr 𝔖.D' T'.sites Z'.data ε' := by rw [hdata]; exact hregs.mono_set hT'
  have hreg' : IsRegularData hr 𝔖.D' T'.sites Z'.data ε := hregs'.mono hε'ε
  have hU' : IsReferenceField (𝔖.onSupport T'.sites hT') hG t U := hU.onSupport hT'
  have hZ' : (𝔖.onSupport T'.sites hT').IsReferenceCentre hr hG ν U Z' :=
    { toIsRegularCentre := by
        rw [hν₀, hν₁]
        exact hS.isRegularCentre hK hfit hM hR T' hε ((le_div_iff₀' hCd').1 hε₇) hreg' (hdata ▸ hcen'.restrict_field) hcen'.radius_eq hcen'.bound_eq
      data_eq := fun i hi b hb hbT ↦ by
        rw [hdata]; exact hZ.data_eq i hi b hb (Scales.bondsWithin_mono hT' hbT)
      radius_le := hZ.radius_le.trans_eq (hcen.radius_eq.trans hcen'.radius_eq.symm)
      bound_eq := (hcen'.bound_eq.trans hcen.bound_eq.symm).trans hZ.bound_eq }
  -- the values of the form
  obtain ⟨A, hA⟩ : ∃ A : Form1 N S.size, A = fun μ x ↦ if (μ, x) ∈ bondsIn X₀ then B μ x else 0 := ⟨_, rfl⟩
  have hXt := D₀.ef_preimage_toTorus X₀
  have hAval {μ : Fin 4} {x : Site S.size} (hb : (μ, x) ∈ bondsIn X₀) {i : ℕ} (hi : InLayer D₀.toSeqDom Ω j₀ i (x.cast D₀.size_eq_N0)) : S.spacing i * ‖A μ x‖ ≤ tb := by
    have h₁ := hform.form_sup i _ hi μ ((cast_mem_bondsOf_fineSet_iff hXt).2 hb)
    rw [Form1.cast_apply_cast, D₀.sp_toSeqDom] at h₁
    rw [hA]
    simp only [ite_eq_left hb]
    exact h₁.trans (hτ i hi.le)
  have hA0 {μ : Fin 4} {x : Site S.size} (hb : (μ, x) ∉ bondsIn X₀) : A μ x = 0 := by rw [hA]; exact ite_eq_right hb
  have hex (x : Site S.size) : ∃ i, InLayer D₀.toSeqDom Ω j₀ i (x.cast D₀.size_eq_N0) := (exists_inLayer h0 j₀ _).imp fun _ h ↦ h.1
  have hA₀ (μ : Fin 4) (x : Site S.size) : S.spacing 0 * ‖A μ x‖ ≤ tb := by
    by_cases hb : (μ, x) ∈ bondsIn X₀
    · obtain ⟨i, hi⟩ := hex x
      exact (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le i)) (norm_nonneg _)).trans (hAval hb hi)
    · rw [hA0 hb, norm_zero, mul_zero]; exact htb
  have hAY (x : Site S.size) (hx : x ∈ 𝔖.Y) (μ : Fin 4) : 𝔖.D.spacingAt x * ‖A μ x‖ ≤ tb := by
    by_cases hb : (μ, x) ∈ bondsIn X₀
    · obtain ⟨i, hi⟩ := hex x
      exact (mul_le_mul_of_nonneg_right (S.spacing_monotone (hlayer x hx i hi)) (norm_nonneg _)).trans (hAval hb hi)
    · rw [hA0 hb, norm_zero, mul_zero]; exact htb
  -- the current of the base on the smaller support, with the constants of the pair
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 4 * tb + C₁ * (ε + η) := ⟨_, rfl⟩
  have hJ₁ (x : Site S.size) (hx : x ∈ T'.sites) : 𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x‖ ≤ m := by
    have h₁ := hcrude hmT hε hε₁ hη (hηε'.trans hε₁) (hηε'.trans (le_mul_of_one_le_left hε hCd₁)) (hmin.mono_size hϱ'.1.1) (⟨𝔖.D, 𝔖.D', T'.sites, X₁, 𝔖.Ω_subset, hX₁⟩ : LocalisedSetting he R he' R') Subset.rfl hΛs x hx
    exact h₁.trans (by linarith only [hm, htb])
  have hm₄ : 4 * tb ≤ m := by
    have : 0 ≤ C₁ * (ε + η) := mul_nonneg (zero_le_one.trans hC₁) (add_nonneg hε hη)
    linarith only [hm, this]
  have hW₁ : IsBaseRep (𝔖.onSupport T'.sites hT') hG ν.βd m (U.extend 1).toConfig A W := by
    rw [hA]
    exact (hform.isBaseRep D₀ hβ h0 htb hτ hVG (𝔖.onSupport T'.sites hT') (fun x hx ↦ hX x (hT' hx)) hoff (fun x hx ↦ hlayer x (hT' hx)) hm₄ hJ₁).congr hV (.refl _ _)
  obtain ⟨g₀, hflow⟩ := hbase hSL hmT (𝔖.onSupport T'.sites hT') (ν := ν) hfit hϱ.2.1 hM hR hν₀ T' rfl hε hε₃ hU' ht ht₃ hZ' hreg' hcen'' hW₁ hη ((mul_le_mul_of_nonneg_right hA₃C hη).trans hηε) (((hmin.mono_size hϱ'.2.1).mono le_rfl le_rfl (fun _ _ ↦ Subset.rfl) (fun x hx ↦ hX₁ x hx (DomainSeq.self_mem_unitCube x))).congr (hV.symm.mono (hT'.trans 𝔖.Y_subset_X)) (.refl _ _)) Subset.rfl hΛ hΛ₀
  -- the current of the base, with the numbers of the reference field and of the form
  have hJ (x : Site S.size) (hx : x ∈ 𝔖.Y) : 𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x‖ ≤ C₀ * (t + tb) := by
    rcases Nat.eq_zero_or_pos (𝔖.D'.toDomSeq.sc x) with hsc | hsc
    · have hsp : 𝔖.D'.spacingAt x = S.spacing 0 := by rw [DomainSeq.spacingAt, hsc]
      have hP (ν' : Fin 4) (y : Site S.size) (μ : Fin 4) (hc : plaqCorners y ν' μ ⊆ 𝔖.X) : hs (((plaq (U.extend 1).toConfig ν' μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t := by
        have h₁ := plaqDev_extend_le_of_mem_regularFields 𝔖.D hG ht hU.mem_regularFields 1 (Nat.zero_le S.k) (x := y) (ν := ν') (ρ := μ) (fun z hz ↦ mem_inter.2 ⟨hc hz, by rw [𝔖.D.Ω_zero]; exact mem_univ z⟩)
        rw [div_self hs₀.ne', one_pow, mul_one] at h₁
        exact h₁
      rw [hsp, ← le_div_iff₀' (pow_pos hs₀ 3)]
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg hC₀₀.le htt) (pow_pos hs₀ 3).le)).2 fun μ ↦ ?_
      rw [le_div_iff₀' (pow_pos hs₀ 3)]
      have hin : (μ, x) ∈ innerBondsIn 𝔖.X := innerBondsIn_mono (𝔖.unitCube_subset x hx) (DomainSeq.mem_innerBondsIn_unitCube μ)
      have hin' := mem_innerBondsIn.1 hin
      have h₇ := (le_div_iff₀' (by positivity)).1 ht₇
      have h₈ := (le_div_iff₀' (by positivity)).1 hb₇
      have h₁ := spacing_pow_mul_norm_current_le_of_expMul hG G.carrier_le_complexified hUG (A := A) (D := 𝔖.X) (t := t) htb hW₁.eq (fun b hb ↦ ⟨hW₁.form_mem b hb, hA₀ b.1 b.2⟩) hin
        (fun ν' hν' y hy ↦ by
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact hP ν' _ μ (hin' ν' hν').1
          · rw [Finset.mem_singleton.1 hy]; exact hP ν' _ μ (hin' ν' hν').2)
        (by linarith only [h₇]) ((le_div_iff₀' (by positivity)).2 (by linarith only [h₇, mul_nonneg hsN.le ht])) ((le_div_iff₀' (by positivity)).2 (by linarith only [h₈]))
      refine h₁.trans (mul_le_mul_of_nonneg_right ?_ htt)
      have : 0 ≤ C₂ * (2 * (L : ℝ) ^ 2 + 1) := by positivity
      linarith only [hC₀, this]
    · have hxT : x ∈ T'.sites := by
        by_contra hxT
        refine absurd hsc (Nat.not_lt.2 (Nat.le_zero.2 ?_))
        by_contra hne
        exact hxT (H'.hasCollar.Ω_one_subset (𝔖.D'.Ω_anti (Nat.one_le_iff_ne_zero.2 hne) (𝔖.D'.mem_toDomSeq_Ω.1 (𝔖.D'.toDomSeq.mem_sc x))))
      have h₁ := hsharp hSL hmT (𝔖.onSupport T'.sites hT') (ν := ν) hfit hϱ.1.2 hM hR hν₀ hν₁ T' rfl hε'₀ (by have := (le_div_iff₀' (by positivity)).1 ht₅; linarith only [this, hε']) hU' ht ht₂ hZ' hregs' (B := ⟨W, A, g₀⟩) hflow htb hb₂ (fun y hy μ ↦ hAY y (hT' hy) μ) x hxT hsc
      refine h₁.trans ?_
      have h₂ : C₂ * (ε' + tb) ≤ C₂ * (2 * (L : ℝ) ^ 2 + 1) * (t + tb) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC₂₀.le
        have := mul_nonneg hL₀.le htb
        linarith only [hε', this, ht]
      refine h₂.trans (mul_le_mul_of_nonneg_right ?_ htt)
      linarith only [hC₀, hN]
  have hW : IsBaseRep 𝔖 hG ν.βd (C₀ * (t + tb)) (U.extend 1).toConfig A W := by
    rw [hA]
    refine (hform.isBaseRep D₀ hβ h0 htb hτ hVG 𝔖 hX hoff hlayer ?_ hJ).congr hV (.refl _ _)
    have h₁ : 4 ≤ C₀ := by
      have : 0 ≤ C₂ * (2 * (L : ℝ) ^ 2 + 1) := by positivity
      linarith only [hC₀, hN, this]
    exact mul_le_mul h₁ (by linarith only [ht]) htb hC₀₀.le
  -- the continuation to the larger support
  have hA₄' : A₄ * (C₀ * (t + tb)) ≤ C * (t + tb) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hA₄C' htt
  have hτ₄ : C₀ * (t + tb) ≤ c₄ := by
    have h₁ := (le_div_iff₀' (by positivity)).1 ht₈
    have h₂ := (le_div_iff₀' (by positivity)).1 hb₈
    linarith only [h₁, h₂]
  have h := hext hSL hmT 𝔖 (ν := ν) hfit hϱ.2.2 hM hR hν₀ hν₁ ha T T' hTY hT' hlay hε hε₄ hU ht ht₄ hZ hreg hcen hreg' hcen'' (fun i hi b _ _ ↦ by rw [hdata]) (mul_nonneg hC₀₀.le htt) hτ₄ (hA₄'.trans hCν) (hA₄'.trans hCε) hW hflow.eq_gauge hflow.gauge_mem hflow.gauge_bc hflow.norm_Ad_le
  rw [hA] at h
  exact ⟨_, h.isBaseRep.mono (mul_le_mul_of_nonneg_right hC₀C htt), h.isDefined, h.eq_gauge, h.gauge_mem, h.gauge_bc, h.norm_Ad_le⟩

end CoreLean.WilsonLoop

end
