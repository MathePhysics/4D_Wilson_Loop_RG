module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.ComparisonModulus
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.ProductLipschitz

/-!
# Transforms of small moves of the trivial configuration

Core (`BALABAN_CORE.tex`), the proof of `prop:third-configuration`, "The third configuration next to the
surface".  There the third configuration is `c₁ = (e^{ia₀T₁})^{κ₁}`, `κ₁ = w'w''w'''`, with
`e^{ia₀T₁} = e^{ia₀Ad⁻¹𝓗'} e^{ia₀Ad⁻¹𝓗''} e^{ia₀𝓗'''}`, by the three identities of `eq:third-inside`.  The
bounds of `T₁` and of its first differences are formed with the trivial configuration, those of the
three fields with the configurations `c₁^r`, `U_{h,1/2}`, and `id`.

This file has the step for one identity.  Let `V` be a gauge field which on a set `T` is
`(e^{ia₀F})^u`, with `u` with values in `G` and `F` small in the unit `a_j` with the modulus of its
first differences (`IsSmallMoveOfOne`).  Then a move `(e^{ia₀H}V)^w` with a form `H` for which the left
side of `eq:comparison` is small is of the same kind, at the sites whose neighbourhood lies in `T`.
The proposition is the step applied three times, from the trivial configuration.

## Main definitions

* `IsSmallMoveOfOne`: a configuration is `(e^{ia₀F})^u` on a set, with the bounds.

## Main statements

* `isSmallMoveOfOne_one`: the trivial configuration.
* `exists_isSmallMoveOfOne_move`: the step.

## References

* Core `prop:third-configuration`(iv), `eq:third-inside`, `lem:product`, `prop:interior-schauder`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices LatticePaths LatticeKappa Transports WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : Scales}

/-- **A transform of a small move of the trivial configuration** (Core, `prop:third-configuration`(iv),
the objects `T₁` and `κ₁`): on the bonds of `T` the configuration `c` is `(e^{ia₀F})^u` with `F` with
values in `𝔤ᶜ`, and at the sites of `T` the numbers `a_j‖F‖ + a_j²‖∇F‖` and `‖u - 1‖` are at most `s`,
and the increments of the first differences of `F` at most `s (|x - z|₁/L^j)^β`. -/
structure IsSmallMoveOfOne (G : GaugeGroup N) (j : ℕ) (β s : ℝ) (T : Finset (Site S.size))
    (c : Config N S.size) (F : Form1 N S.size) (u : Site S.size → GLN) : Prop where
  eqOn : EqOnBondsIn T c ((expMul (S.spacing 0 : ℂ) F 1).gauge u)
  form_mem : ∀ b ∈ bondsIn T, F b.1 b.2 ∈ G.lieC
  unitNorm_le : ∀ x ∈ T, unitNorm 1 F (S.spacing j) x ≤ s
  increment_le : ∀ x ∈ T, ∀ z, d1 x z ≤ S.L ^ j → ∀ γ, IsShortest x z γ →
    S.spacing j ^ 2 * gradIncrement 1 F x z γ ≤ s * ((d1 x z : ℝ) / S.L ^ j) ^ β
  norm_sub_one_le : ∀ x ∈ T, ‖((u x : GLN) : Mat) - 1‖ ≤ s

/-- The trivial configuration is a transform of a small move of itself, with the constant `0`. -/
theorem isSmallMoveOfOne_one (G : GaugeGroup N) (hG : G.LieInput) (j : ℕ) (β : ℝ)
    (T : Finset (Site S.size)) :
    IsSmallMoveOfOne G j β 0 T (1 : Config N S.size) 0 fun _ ↦ 1 where
  eqOn b _ := by simp [expMul, Config.gauge]
  form_mem _ _ := (G.lieCSubmodule hG).zero_mem
  unitNorm_le x _ := by simp [unitNorm, gradU, Dfw, Ad, ← Pi.zero_def]
  increment_le x _ z _ γ _ := by rw [gradIncrement_zero, mul_zero, zero_mul]
  norm_sub_one_le x _ := by simp

/-- **A move of a transform of a small move of the trivial configuration** (Core, the proof of
`prop:third-configuration`, "The third configuration next to the surface"): for `0 < β < 1` there are
`C ≥ 1` and `s₀ > 0`, depending on `β` and `N` only, with the following property.  Let the gauge field
`V` be `(e^{ia₀F})^u` on `T` with the constant `t ≤ s₀` and with `u` with values in `G`, let `H` have its
values in `𝔤ᶜ`, let the left side of `eq:comparison` for `H` over `V` in the unit `a_j` and `‖w - 1‖` be at
most `s ≤ s₀` at the sites of `T`, and let `c = (e^{ia₀H}V)^w` on the bonds of `T`.  Then `c` is
`(e^{ia₀F'})^{wu}` with the constant `C(s + t)`, on every set of sites whose neighbourhoods of the size
`5L^j` lie in `T`. -/
theorem exists_isSmallMoveOfOne_move [NeZero N] {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C s₀ : ℝ, 1 ≤ C ∧ 0 < s₀ ∧ ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (_ : DomainSeq S e he R) ⦃G : GaugeGroup N⦄, G.LieInput → ∀ ⦃j : ℕ⦄, 16 * S.L ^ j ≤ S.size →
      ∀ ⦃T T' : Finset (Site S.size)⦄, (∀ x ∈ T', siteNbhd {x} (5 * S.L ^ j) ⊆ T) →
      ∀ ⦃V : GField G S.size⦄ ⦃F : Form1 N S.size⦄ ⦃u : Site S.size → GLN⦄ ⦃t : ℝ⦄, t ≤ s₀ →
      (∀ x, u x ∈ G.carrier) → IsSmallMoveOfOne G j β t T V.toConfig F u →
      ∀ ⦃H : Form1 N S.size⦄ ⦃s : ℝ⦄, s ≤ s₀ → (∀ b ∈ bondsIn T, H b.1 b.2 ∈ G.lieC) →
      (∀ x ∈ T, comparisonFieldSize V H (S.spacing j) x ≤ s) →
      ∀ ⦃w : Site S.size → GLN⦄, (∀ x ∈ T, ‖((w x : GLN) : Mat) - 1‖ ≤ s) →
      ∀ ⦃c : Config N S.size⦄,
      EqOnBondsIn T c ((expMul (S.spacing 0 : ℂ) H V.toConfig).gauge w) →
      ∃ F' : Form1 N S.size, IsSmallMoveOfOne G j β (C * (s + t)) T' c F' fun x ↦ w x * u x := by
  obtain ⟨K, hK⟩ : ∃ K, K = InteriorSchauder.CI β := ⟨_, rfl⟩
  have hK₀ : 0 ≤ K := hK ▸ InteriorSchauder.CI_nonneg hβ hβ₁
  have hcut : 0 < retainedVectorSchauderGaugeCutoff N := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
    unfold retainedVectorSchauderGaugeCutoff
    positivity
  refine ⟨20 * K + 2100, min (1 / 1024) (retainedVectorSchauderGaugeCutoff N), by linarith,
    lt_min (by norm_num) hcut, ?_⟩
  intro S e he R _ D G hG j hroom T T' hT V F u t ht hu hV H s hs hHC hH w hw c hc
  have h₀ := S.spacing_pos 0
  have ha := S.spacing_pos j
  have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (Nat.one_le_cast.2 S.L_pos)
  have haj : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := S.spacing_eq_pow_mul j
  have h₀a : S.spacing 0 ≤ S.spacing j := haj ▸ le_mul_of_one_le_left h₀.le hLj
  have h1 : IsGField G (1 : Config N S.size) := .one
  have hLj' : 1 ≤ S.L ^ j := Nat.one_le_pow _ _ S.L_pos
  -- the sites near those of `T'`
  have hnear : ∀ x ∈ T', ∀ p, dinf p x ≤ 5 * S.L ^ j → p ∈ T := fun x hx p hp ↦
    hT x hx (mem_siteNbhd.2 ⟨x, mem_singleton_self x, hp⟩)
  have hball : ∀ x ∈ T', ∀ p, d1 x p ≤ S.L ^ j → p ∈ T ∧ ∀ μ, p + unit _ μ ∈ T := fun x hx p hp ↦ by
    have h : dinf p x ≤ S.L ^ j := (dinf_comm p x).trans_le ((dinf_le_d1 x p).trans hp)
    refine ⟨hnear x hx p (by omega), fun μ ↦ hnear x hx _ ?_⟩
    have h₂ := dinf_triangle (p + unit _ μ) p x
    have h₃ := dinf_add_unit p μ
    omega
  -- the form in the gauge of `F`
  obtain ⟨E, hE⟩ : ∃ E, E = expMul (S.spacing 0 : ℂ) F 1 := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : Site S.size → GLN, u' = fun x ↦ (u x)⁻¹ := ⟨_, rfl⟩
  have hu'G : ∀ x, u' x ∈ G.carrier := fun x ↦ hu' ▸ G.carrier.inv_mem (hu x)
  have hVE : EqOnBondsIn T (V.toConfig.gauge u') E := fun b hb ↦ by
    have h := hV.eqOn b hb
    simp only [Config.gauge, hu', ← hE] at h ⊢
    rw [h]
    group
  obtain ⟨H', hH'⟩ : ∃ H', H' = AdF1 u' H := ⟨_, rfl⟩
  have hHs : ∀ p ∈ T, unitNorm V.toConfig H (S.spacing j) p ≤ s := fun p hp ↦
    (unitNorm_le_comparisonFieldSize V H ha.le p).trans (hH p hp)
  have hn₁ : ∀ p ∈ T, (∀ μ, p + unit _ μ ∈ T) → unitNorm E H' (S.spacing j) p ≤ s := fun p hp hp' ↦ by
    have h : unitNorm E H' (S.spacing j) p =
        unitNorm (V.toConfig.gauge u') H' (S.spacing j) p := by
      simp only [unitNorm, gradU_congr_of_eqOnBondsIn hVE (S.spacing 0 : ℂ) hp hp']
    rw [h, hH', unitNorm_gauge _ (G.unitary _ (hu'G p))]
    exact hHs p hp
  -- the norms with the trivial configuration
  have ht₁ : t ≤ 1 / 1024 := ht.trans (min_le_left _ _)
  have hs₁ : s ≤ 1 / 1024 := hs.trans (min_le_left _ _)
  have haF : ∀ p ∈ T, ∀ μ, S.spacing j * ‖F μ p‖ ≤ t := fun p hp μ ↦
    (mul_norm_le_unitNorm (U := 1) ha.le μ).trans (hV.unitNorm_le p hp)
  have hn₂ : ∀ p ∈ T, (∀ μ, p + unit _ μ ∈ T) → unitNorm 1 H' (S.spacing j) p ≤ 2 * s :=
    fun p hp hp' ↦ by
      have h := unitNorm_le_expMul (c := H') h1 h₀a (ht₁.trans (by norm_num)) (haF p hp)
      rw [← hE] at h
      have h₂ := hn₁ p hp hp'
      have h₃ : 0 ≤ unitNorm E H' (S.spacing j) p := unitNorm_nonneg ha.le
      have h₄ := mul_le_mul_of_nonneg_right (show 1 + 16 * t ≤ 2 by linarith only [ht₁]) h₃
      linarith only [h, h₂, h₄]
  obtain ⟨F', hF'⟩ : ∃ F', F' = movedForm (S.spacing 0) H' F := ⟨_, rfl⟩
  -- the values of the three forms at a bond
  have hsm : ∀ {M : Mat} {q : ℝ}, S.spacing j * ‖M‖ ≤ q → q ≤ 1 / 512 → S.spacing 0 * ‖M‖ < 1 / 4 :=
    fun hM hq ↦ ((mul_le_mul_of_nonneg_right h₀a (norm_nonneg _)).trans (hM.trans hq)).trans_lt
      (by norm_num)
  have hs' : 2 * s ≤ 1 / 512 := by linarith only [hs₁]
  have ht' : t ≤ 1 / 512 := by linarith only [ht₁]
  have hself : ∀ x : Site S.size, d1 x x ≤ S.L ^ j := fun x ↦ by simp [d1_self]
  have hval : ∀ x ∈ T', ∀ μ, S.spacing 0 * ‖H' μ x‖ < 1 / 4 ∧ S.spacing 0 * ‖F μ x‖ < 1 / 4 :=
    fun x hx μ ↦ by
      obtain ⟨hp, hp'⟩ := hball x hx x (hself x)
      exact ⟨hsm ((mul_norm_le_unitNorm (U := 1) ha.le μ).trans (hn₂ x hp hp')) hs',
        hsm (haF x hp μ) ht'⟩
  refine ⟨F', ?_, ?_, ?_, ?_, ?_⟩
  · -- the configuration
    rintro ⟨μ, x⟩ hb
    obtain ⟨hxT, hxμ⟩ := mem_bondsIn.1 hb
    have hbT : (μ, x) ∈ bondsIn T :=
      mem_bondsIn.2 ⟨(hball x hxT x (hself x)).1, (hball x hxT x (hself x)).2 μ⟩
    have h₂ := hc _ hbT
    have h₃ := hV.eqOn _ hbT
    have h₄ := expU_movedForm (hval x hxT μ).1 (hval x hxT μ).2
    have h₅ : expU ((Complex.I * (S.spacing 0 : ℂ)) • H' μ x) =
        (u x)⁻¹ * expU ((Complex.I * (S.spacing 0 : ℂ)) • H μ x) * u x := by
      have h := expU_conj ((u x)⁻¹) ((Complex.I * (S.spacing 0 : ℂ)) • H μ x)
      rw [inv_inv, Ad_smul] at h
      rw [h, hH', hu']
      rfl
    rw [← hF', h₅] at h₄
    simp only [Config.gauge, expMul] at h₂ h₃ ⊢
    rw [h₂, h₃, h₄]
    simp only [Pi.one_apply, mul_one]
    group
  · rintro ⟨μ, x⟩ hb
    obtain ⟨hxT, hxμ⟩ := mem_bondsIn.1 hb
    have hbT : (μ, x) ∈ bondsIn T :=
      mem_bondsIn.2 ⟨(hball x hxT x (hself x)).1, (hball x hxT x (hself x)).2 μ⟩
    have hn : ∀ {M : Mat}, S.spacing 0 * ‖M‖ < 1 / 4 → ‖(S.spacing 0 : ℂ) • M‖ < 1 / 4 := fun hM ↦ by
      rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
    have hmem : H' μ x ∈ G.lieC := hH' ▸ GaugeGroup.Ad_mem_lieC_of_mem (hu'G x) (hHC _ hbT)
    rw [hF', movedForm_apply]
    exact (G.lieCSubmodule hG).smul_mem _ (psi_mem_lieC hG ((G.lieCSubmodule hG).smul_mem _ hmem)
      ((G.lieCSubmodule hG).smul_mem _ (hV.form_mem _ hbT)) (hn (hval x hxT μ).1)
        (hn (hval x hxT μ).2))
  · intro x hx
    obtain ⟨hp, hp'⟩ := hball x hx x (hself x)
    have h₂ := hn₂ x hp hp'
    have h₃ := hV.unitNorm_le x hp
    have h := unitNorm_movedForm_le h1 h₀a (h₂.trans hs') (h₃.trans ht')
    rw [← hF'] at h
    have hs₂ : 0 ≤ s := (comparisonFieldSize_nonneg V H ha.le x).trans (hH x hp)
    have ht₂ : 0 ≤ t := (unitNorm_nonneg ha.le).trans h₃
    have h₄ := mul_nonneg hK₀ (add_nonneg hs₂ ht₂)
    linarith only [h, h₂, h₃, h₄, hs₂, ht₂]
  · intro x hx z hz γ hγ
    obtain ⟨hp, hp'⟩ := hball x hx x (hself x)
    have hbz : ∀ p, d1 x p ≤ d1 x z → p ∈ T ∧ ∀ μ, p + unit _ μ ∈ T := fun p h ↦
      hball x hx p (h.trans hz)
    -- the distance in the unit
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (d1 x z : ℝ) / (S.L : ℝ) ^ j := ⟨_, rfl⟩
    have hLp : (0 : ℝ) < (S.L : ℝ) ^ j := zero_lt_one.trans_le hLj
    have hδ₀ : 0 ≤ δ := hδ ▸ by positivity
    have hδ₁ : δ ≤ 1 := by
      rw [hδ, div_le_one hLp]
      exact_mod_cast hz
    have hδa : S.spacing 0 * d1 x z / S.spacing j = δ := by
      rw [hδ, haj, mul_comm _ (S.spacing 0), mul_div_mul_left _ _ h₀.ne']
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = δ ^ β := ⟨_, rfl⟩
    have hδq : δ ≤ q := hq ▸ InteriorSchauder.le_rpow_self hδ₀ hδ₁ hβ hβ₁.le
    -- the modulus over `V`
    have hgauge : HasSmallGauge G (S.spacing 0) V.toConfig x (S.L ^ j) := by
      have haj' : ((S.L ^ j : ℕ) : ℝ) * S.spacing 0 = S.spacing j := by rw [haj, Nat.cast_pow]
      refine ⟨u', F, hu'G, fun i p h h' ↦ ?_, fun i k p h _ _ _ ↦ ?_⟩
      · have hpT := hnear x hx p (h.trans (Nat.mul_le_mul_right _ (by norm_num)))
        have hb : (i, p) ∈ bondsIn T :=
          mem_bondsIn.2 ⟨hpT, hnear x hx _ (h'.trans (Nat.mul_le_mul_right _ (by norm_num)))⟩
        refine ⟨hV.form_mem _ hb, ?_, ?_⟩
        · rw [haj']
          exact (haF p hpT i).trans (ht.trans (min_le_right _ _))
        · rw [hVE _ hb, hE, expMul, smul_smul, Pi.one_apply, Pi.one_apply, mul_one]
      · have hpT := hnear x hx p (h.trans (Nat.mul_le_mul_right _ (by norm_num)))
        rw [haj']
        exact ((sq_mul_norm_gradU_le_unitNorm (U := 1) (c := F) ha.le (k, i)).trans
          (hV.unitNorm_le p hpT)).trans (ht.trans (min_le_right _ _))
    have k₁ := hgauge.sq_mul_gradIncrement_le D hroom hβ hβ₁
      (fun p h ↦ hH p (hnear x hx p (h.trans (Nat.mul_le_mul_right _ (by norm_num))))) hz hγ
    rw [← hδ, ← hq, ← hK] at k₁
    -- over `e^{ia₀F}`
    have k₂ : gradIncrement V.toConfig H x z γ = gradIncrement E H' x z γ := by
      have hhol : (V.toConfig.gauge u').hol γ = E.hol γ := Config.hol_congr hVE fun b hb ↦ by
        obtain ⟨h1, h2⟩ := between_of_shortest hγ b hb
        exact ⟨(hbz _ (by omega)).1, (hbz _ (by omega)).1⟩
      have hx₁ := gradU_congr_of_eqOnBondsIn (c := H') hVE (S.spacing 0 : ℂ) hp hp'
      have hz₁ := gradU_congr_of_eqOnBondsIn (c := H') hVE (S.spacing 0 : ℂ) (hbz z le_rfl).1
        (hbz z le_rfl).2
      rw [← gradIncrement_gauge (u := u') (G.unitary _ (hu'G x)) hγ, ← hH']
      simp only [gradIncrement, hhol, hx₁, hz₁]
    rw [k₂] at k₁
    -- over the trivial configuration
    have hm₁ : ∀ p, d1 x p ≤ d1 x z → unitNorm 1 H' (S.spacing j) p ≤ 2 * s := fun p h ↦
      hn₂ p (hbz p h).1 (hbz p h).2
    have hm₂ : ∀ p, d1 x p ≤ d1 x z → unitNorm 1 F (S.spacing j) p ≤ t := fun p h ↦
      hV.unitNorm_le p (hbz p h).1
    have hs₂ : 0 ≤ s := (comparisonFieldSize_nonneg V H ha.le x).trans (hH x hp)
    have ht₂ : 0 ≤ t := (unitNorm_nonneg ha.le).trans (hV.unitNorm_le x hp)
    have k₃ := sq_mul_abs_gradIncrement_expMul_sub_le h1 h₀a (ht₁.trans (by norm_num)) hγ
      (by rw [← div_le_one ha, hδa]; exact hδ₁) hm₂ hm₁
    rw [← hE, hδa] at k₃
    have k₄ := sq_mul_gradIncrement_movedForm_le (m := 2 * s + t) h1 h₀a
      (by linarith only [hs₁, ht₁]) hγ
      (fun p h ↦ (hm₁ p h).trans (by linarith only [ht₂]))
      (fun p h ↦ (hm₂ p h).trans (by linarith only [hs₂]))
    rw [← hF', hδa] at k₄
    have k₅ := hV.increment_le x hp z hz γ hγ
    rw [← hδ, ← hq] at k₅ ⊢
    -- the sum
    have k₆ := mul_le_mul_of_nonneg_left (neg_abs_le (gradIncrement E H' x z γ -
      gradIncrement 1 H' x z γ)) (sq_nonneg (S.spacing j))
    have hst : 0 ≤ s + t := add_nonneg hs₂ ht₂
    have k₇ : 47 * t * (2 * s) * δ ≤ s * q := by
      have h : 47 * t * (2 * s) ≤ s := by
        have := mul_le_mul_of_nonneg_right ht₁ hs₂
        linarith only [this, hs₂]
      exact mul_le_mul h hδq hδ₀ hs₂
    have k₈ : 7680 * (2 * s + t) ^ 2 * δ ≤ 60 * (2 * s + t) * q := by
      have h : 7680 * (2 * s + t) ^ 2 ≤ 60 * (2 * s + t) := by
        have := mul_le_mul_of_nonneg_right (show 2 * s + t ≤ 1 / 128 by linarith only [hs₁, ht₁])
          (show 0 ≤ 2 * s + t by linarith only [hs₂, ht₂])
        linarith only [this]
      exact mul_le_mul h hδq hδ₀ (by linarith only [hs₂, ht₂])
    have hq₀ : 0 ≤ q := hδ₀.trans hδq
    have k₉ : 0 ≤ K * t * q := by positivity
    have k₁₀ : 0 ≤ s * q := mul_nonneg hs₂ hq₀
    have k₁₁ : 0 ≤ t * q := mul_nonneg ht₂ hq₀
    linarith only [k₁, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁]
  · intro x hx
    obtain ⟨hp, hp'⟩ := hball x hx x (hself x)
    have h₂ := hw x hp
    have h₃ := hV.norm_sub_one_le x hp
    have hs₂ : 0 ≤ s := (norm_nonneg _).trans h₂
    have ht₂ : 0 ≤ t := (norm_nonneg _).trans h₃
    have h₄ := mul_nonneg hK₀ (add_nonneg hs₂ ht₂)
    have h₅ : ((w x * u x : GLN) : Mat) - 1 = ((w x : Mat) - 1) * (u x : Mat) + ((u x : Mat) - 1) := by
      rw [Units.val_mul]
      noncomm_ring
    have h₆ : ‖((w x : Mat) - 1) * (u x : Mat)‖ ≤ s := by
      rw [CStarRing.norm_mul_mem_unitary _ (G.unitary _ (hu x))]
      exact h₂
    rw [h₅]
    refine (norm_add_le _ _).trans ?_
    linarith only [h₃, h₄, h₆, hs₂, ht₂]

end CoreLean.WilsonLoop

end
