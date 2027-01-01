module

public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.FormBoundsNear
public import CoreLean.WilsonLoop.Core.FormModulus

/-!
# One step of the recursion for the distance of the flow from the path of the data

Let `W_s = e^{ia₀𝒮_s}e^{isa₀𝒜}W₀`.  After a step of length `h` the field `𝒮_{s+h}` is the form of the product of
`e^{ia₀Z}`, where `Z = h(δ_s - 𝒜)` up to the second order in `h`, and of the conjugate of `e^{ia₀𝒮_s}` by `e^{iha₀𝒜}`.
If `𝒮_s` has the bound `φ` at `x` and `δ_s - 𝒜` the bound `K(m + φ)`, both with the modulus `(r/b)^β`, then `𝒮_{s+h}` has
the bound `φ + hC(m + φ)`, with a constant `C` which does not depend on `h` and `β`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_hasModulusAt_step`

## References

* Core `lem:collar-flow`, "(ii), the closeness" ("we obtain `Φ_s ≤ C + C∫Φ`") and "(ii), the Hölder supremum".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Blocks Transports LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

omit [NeZero N] in
/-- The norm of the move at the sites near a site of `Y'`, in the unit at this site. -/
theorem unitNorm_near_of_weighted [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ ϑ : ℝ} (hδ : 0 ≤ δ)
    (hRM : S.L ≤ R * S.L ^ e) (hRM' : 2 * S.L ≤ R' * S.L ^ e')
    (hsc : ∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y → 𝔖.D'.toDomSeq.sc x = 0)
    {U : Config N S.size} {H : Form1 N S.size} {x p : Site S.size} (hx : x ∈ 𝔖.Y)
    (hH : 𝔖.weightedUnitNorm δ U H x ≤ ϑ) (hp : d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x) :
    unitNorm U H (𝔖.D.spacingAt x) p ≤ (S.L : ℝ) ^ 2 * Real.exp (4 * S.L * δ) * ϑ := by
  have hp' : d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x := hp.trans (Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x))
  have hpp : p ∈ 𝔖.plusSites := by
    by_cases hpY : p ∈ 𝔖.Y
    · exact 𝔖.Y_subset_plusSites hpY
    · refine Finset.mem_inter.2 ⟨𝔖.mem_X_of_d1_le hx hp', mem_siteNbhd.2 ⟨x, hx, ?_⟩⟩
      rw [hsc x hx p hp hpY, pow_zero] at hp
      exact (dinf_comm p x).trans_le ((dinf_le_d1 x p).trans hp)
  have h₁ := (le_weightedUnitNorm (𝔖 := 𝔖) (δ := δ) (U := U) (c := H) (x := x) hpp).trans hH
  have h₂ : 𝔖.D'.siteDist x p ≤ 4 * (1 : ℕ) * S.L :=
    𝔖.D'.siteDist_le_of_dinf_le (c := 1) (by omega) (by rw [one_mul]; exact (dinf_le_d1 x p).trans hp)
  have h₃ : unitNorm U H (𝔖.D.spacingAt p) p ≤ Real.exp (4 * S.L * δ) * ϑ := by
    have h₄ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (δ * 𝔖.D'.siteDist x p)).le
    rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at h₄
    have h₅ : 0 ≤ ϑ := weightedUnitNorm_nonneg.trans hH
    refine h₄.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h₅)
    have h₆ := mul_le_mul_of_nonneg_left h₂ hδ
    push_cast at h₆
    linarith only [h₆]
  have h₄ := unitNorm_le_sq_mul (U := U) (c := H) (x := p) (𝔖.D.spacingAt_pos x).le (𝔖.D.spacingAt_pos p).le
    (by exact_mod_cast S.L_pos) (𝔖.D.spacingAt_le_mul_spacingAt hRM
      ((dinf_comm p x).trans_le ((dinf_le_d1 x p).trans hp')))
  have h₅ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (S.L : ℝ))
  linarith only [h₄, h₅]

/-- **One step of the recursion** (Core, `lem:collar-flow`, (ii)): the bound with a modulus at a site `x` of `Y'` of the
form `D'` with `e^{ia₀D'} = e^{ia₀Z}e^{iha₀H}e^{ia₀D}e^{-iha₀H}`, where `Z = hB` up to `ε`. -/
theorem exists_hasModulusAt_step {L : ℕ} (hL : 1 ≤ L) {δ C₁ K : ℝ} (hδ : 0 ≤ δ) (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
      [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L → S.L ≤ R * S.L ^ e → 2 * S.L ≤ R' * S.L ^ e' →
      (∀ x ∈ 𝔖.Y, ∀ y, d1 x y ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 2 → y ∈ 𝔖.X) →
      (∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y → 𝔖.D'.toDomSeq.sc x = 0) →
      (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) →
      ∀ {U : Config N S.size}, IsGField G U → ∀ {ϑ h β m φ ε : ℝ}, 0 < ϑ → ϑ ≤ c → 0 < h → h ≤ 1 → 0 < β → β ≤ 1 →
      0 < m → 0 < φ → 0 ≤ ε → ∀ {H D B Z D' : Form1 N S.size}, (∀ z ∈ 𝔖.Y, 𝔖.weightedUnitNorm δ U H z ≤ ϑ) →
      (∀ z ∈ 𝔖.Y, unitNorm U D (𝔖.D.spacingAt z) z ≤ C₁ * ϑ) →
      (∀ b ∈ bondsIn 𝔖.X, b ∉ bondsIn 𝔖.Y → D b.1 b.2 = 0) →
      (∀ z ∈ 𝔖.Y, unitNorm U B (𝔖.D.spacingAt z) z ≤ C₁ * ϑ) →
      (∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * ‖Z b.1 b.2 - (h : ℂ) • B b.1 b.2‖ ≤ ε) →
      (∀ b ∈ bondsIn 𝔖.X, b ∉ bondsIn 𝔖.Y → Z b.1 b.2 = 0) →
      ∀ x ∈ 𝔖.Y,
      (∀ z ∈ 𝔖.Y, 4 * (𝔖.D.spacingAt z / S.spacing 0) ^ 2 * (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc z * ε ≤ h * ϑ) →
      4 * (𝔖.D.spacingAt x / S.spacing 0) ^ 2 * (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x * ε ≤ h * m →
      (∀ z γ, IsShortest x z γ → d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → 𝔖.D.spacingAt x ^ 2 * gradIncrement U H x z γ ≤
        m * ((d1 x z : ℝ) / (S.L ^ 𝔖.D'.toDomSeq.sc x : ℕ)) ^ β) →
      HasModulusAt β U D (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x φ →
      HasModulusAt β U B (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x (K * (m + φ)) →
      (∀ μ y, d1 x y ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 1 →
        D' μ y = movedForm (S.spacing 0) Z (conjForm (S.spacing 0) ((h : ℂ) • H) D) μ y) →
      HasModulusAt β U D' (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x (φ + h * C * (m + φ)) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = nearFactor L δ := ⟨_, rfl⟩
  have hF₁ : 1 ≤ F := by rw [hF]; exact one_le_nearFactor hL hδ
  have hF₀ : 0 < F := zero_lt_one.trans_le hF₁
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨CH, hCH⟩ : ∃ CH : ℝ, CH = (L : ℝ) ^ 2 * Real.exp (4 * L * δ) := ⟨_, rfl⟩
  have hCH₀ : 0 < CH := by rw [hCH]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 22000 * (CH + F * (C₁ + 1)) := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by rw [hQ]; positivity
  have hFC : C₁ + 1 ≤ F * (C₁ + 1) := le_mul_of_one_le_left (by positivity) hF₁
  refine ⟨1 / Q, 600000000 + 66000 * (K + 1 + 600000001), by positivity, by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hRM hRM' hXn hsc hX U hU ϑ h β m φ ε hϑ hϑc hh hh₁ hβ hβ₁ hm hφ hε H D B Z D' hH hD
    hD0 hB hZ hZ0 x hx hεz hεx hHi hDx hBx hD'
  subst hSL
  have hϑQ : Q * ϑ ≤ 1 := by rwa [le_div_iff₀' hQ₀] at hϑc
  have hCHϑ : 0 ≤ CH * ϑ := by positivity
  have hFϑ : 0 ≤ F * ((C₁ + 1) * ϑ) := by positivity
  have hsum : 22000 * (CH * ϑ) + 22000 * (F * ((C₁ + 1) * ϑ)) ≤ 1 := by rw [hQ] at hϑQ; linarith only [hϑQ]
  have hsum₁ : (C₁ + 1) * ϑ ≤ F * ((C₁ + 1) * ϑ) := by
    have h₁ := mul_le_mul_of_nonneg_right hFC hϑ.le
    linarith only [h₁]
  -- the units
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 𝔖.D.spacingAt x := ⟨_, rfl⟩
  have ha₀ : 0 < a := ha ▸ 𝔖.D.spacingAt_pos x
  have hb₀ := 𝔖.D'.spacingAt_pos x
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = S.L ^ 𝔖.D'.toDomSeq.sc x := ⟨_, rfl⟩
  have hM₀ : 0 < M := by rw [hM]; exact Nat.pow_pos S.L_pos
  have hbM : S.spacing 0 * M = 𝔖.D'.spacingAt x := by
    rw [hM, mul_comm]; push_cast; exact (S.spacing_eq_pow_mul _).symm
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = √(𝔖.D'.spacingAt x / a) := ⟨_, rfl⟩
  have hκ₀ : 0 < κ := by rw [hκ]; exact Real.sqrt_pos.2 (by positivity)
  have hκ₂ : κ ^ 2 = 𝔖.D'.spacingAt x / a := by rw [hκ]; exact Real.sq_sqrt (by positivity)
  have hκa : κ ^ 2 * a = 𝔖.D'.spacingAt x := by rw [hκ₂]; field_simp
  have hκ₁ : κ ≤ 1 := by
    rw [hκ]; refine Real.sqrt_le_one.2 ?_
    rw [div_le_one ha₀, ha]; exact 𝔖.spacingAt_le x
  have hMa : S.spacing 0 * M = κ ^ 2 * a := hbM.trans hκa.symm
  have hκκ : κ ^ 2 ≤ κ := (sq κ).trans_le (mul_le_of_le_one_left hκ₀.le hκ₁)
  have hκs : S.spacing 0 ≤ κ * a := by
    refine ((le_mul_of_one_le_right (S.spacing_pos 0).le (by exact_mod_cast hM₀)).trans_eq hMa).trans ?_
    exact mul_le_mul_of_nonneg_right hκκ ha₀.le
  have has : S.spacing 0 ≤ a := hκs.trans (mul_le_of_le_one_left ha₀.le hκ₁)
  -- a field which vanishes on the bonds outside `Y'`, near `x`
  have hnear {c : Form1 N S.size} {q : ℝ} (hq : 0 ≤ q) (h₁ : ∀ z ∈ 𝔖.Y, unitNorm U c (𝔖.D.spacingAt z) z ≤ q)
      (h₂ : ∀ b ∈ bondsIn 𝔖.X, b ∉ bondsIn 𝔖.Y → c b.1 b.2 = 0) (p : Site S.size) (hp : d1 x p ≤ M) :
      unitNorm U c (κ * a) p ≤ F * q := by
    have h₃ := unitNorm_spacing_near_le (𝔖 := 𝔖) hδ hRM (by omega) hX hsc hU (y := c) (A := 0) h₂
      (q := fun _ ↦ q) (fun _ ↦ hq) (fun z w ↦ mul_le_of_le_one_left hq (Real.exp_le_one_iff.2 (by
        have := mul_nonneg hδ (𝔖.D'.siteDist_nonneg z w)
        linarith only [this])))
      (fun z _ ↦ (weightedUnitNorm_le_iff hq).2 fun y _ ↦ by rw [unitNorm_zero, mul_zero]; exact hq)
      h₁ hx (hM ▸ hp)
    rw [← hF, ← ha, ← hκ₂, ← hκa] at h₃
    have h₄ := (sq_mul_unitNorm_le (U := U) (c := c) (x := p) ha₀.le hκ₁).trans h₃
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < κ ^ 2)
    linarith only [h₄]
  rw [← ha, ← hM] at hDx hBx ⊢
  rw [← ha, ← hM] at hHi
  rw [← hM] at hD'
  rw [← ha] at hεx
  -- the conjugation by `e^{iha₀H}`
  have hHp (p : Site S.size) (hp : d1 x p ≤ M) : unitNorm U ((h : ℂ) • H) a p ≤ h * (CH * ϑ) := by
    have h₁ := unitNorm_near_of_weighted (𝔖 := 𝔖) (U := U) hδ hRM hRM' hsc hx (hH x hx) (hM ▸ hp)
    rw [← ha, ← hCH] at h₁
    refine (unitNorm_smul_le ha₀.le _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left h₁ hh.le
  have hqA : h * (CH * ϑ) ≤ CH * ϑ := mul_le_of_le_one_left hCHϑ hh₁
  have hxM : d1 x x ≤ M := by rw [d1_self]; exact Nat.zero_le _
  have hDp := hnear (c := D) (q := (C₁ + 1) * ϑ) (by positivity)
    (fun z hz ↦ (hD z hz).trans (by linarith only [hϑ])) hD0
  have c₁ := HasModulusAt.conjForm_sub (A := (h : ℂ) • H) (D := D) (k := h * m) hU ha₀ hκ₀ hκ₁ hM₀ hMa hβ hβ₁
    (qA := h * (CH * ϑ)) (by positivity) (by linarith only [hqA, hsum, hFϑ]) hHp (by positivity)
    (fun z γ hγ hd ↦ by
      rw [gradIncrement_smul_eq, Complex.norm_real, Real.norm_of_nonneg hh.le]
      have h₁ := mul_le_mul_of_nonneg_left (hHi z γ hγ hd) hh.le
      linarith only [h₁]) hφ hDx (qD := F * ((C₁ + 1) * ϑ)) (by positivity) hDp
  obtain ⟨Dc, hDc⟩ : ∃ Dc : Form1 N S.size, Dc = conjForm (S.spacing 0) ((h : ℂ) • H) D := ⟨_, rfl⟩
  rw [← hDc] at c₁ hD'
  have c₂ : HasModulusAt β U (Dc - D) a M x (600000000 * (h * (m + φ))) := by
    refine c₁.mono ?_
    have h₁ : CH * ϑ ≤ 1 := by linarith only [hsum, hFϑ, hCHϑ]
    have h₂ : F * ((C₁ + 1) * ϑ) ≤ 1 := by linarith only [hsum, hFϑ, hCHϑ]
    have h₃ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ h * φ)
    have h₄ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ h * m)
    have h₅ : 0 ≤ h * m := by positivity
    have h₆ : 0 ≤ h * φ := by positivity
    linarith only [h₃, h₄, h₅, h₆]
  have hDcs {a' : ℝ} {p : Site S.size} (hs : S.spacing 0 ≤ a')
      (h₁ : unitNorm U ((h : ℂ) • H) a' p ≤ CH * ϑ) (h₂ : unitNorm U D a' p ≤ F * ((C₁ + 1) * ϑ)) :
      unitNorm U Dc a' p ≤ 1 / 128 := by
    have h₃ := unitNorm_conj_small (q := CH * ϑ) hU hs (by linarith only [hsum, hFϑ]) h₁
      (h₂.trans (by linarith only [hsum, hCHϑ]))
    have h₄ := unitNorm_add_le (U := U) (c := Dc - D) (c' := D) (x := p) ((S.spacing_pos 0).le.trans hs)
    rw [sub_add_cancel] at h₄
    rw [← hDc] at h₃
    linarith only [h₃, h₄, h₂, hsum, hCHϑ, hFϑ]
  have c₃ : HasModulusAt β U Dc a M x (φ + 600000000 * (h * (m + φ))) := by
    have h₁ := hDx.add ha₀.le c₂
    rwa [add_sub_cancel] at h₁
  -- the field `Z`
  have hmem {z : Site S.size} (hz : z ∈ 𝔖.Y) (μ : Fin 4) (y : Site S.size)
      (hy : d1 z y ≤ S.L ^ 𝔖.D'.toDomSeq.sc z + 1) : (μ, y) ∈ bondsIn 𝔖.X := by
    have h₁ : y ∈ 𝔖.X := hXn z hz y (hy.trans (Nat.le_succ _))
    have h₂ : y + unit S.size μ ∈ 𝔖.X := hXn z hz _
      (by
        have h₃ := Transports.d1_triangle z y (y + unit S.size μ)
        have h₄ := WalkLocal.d1_add_unit_le y μ
        omega)
    exact mem_bondsIn.2 ⟨h₁, h₂⟩
  have hcrude {z : Site S.size} (hz : z ∈ 𝔖.Y) := hasModulusAt_of_values (c := Z - (h : ℂ) • B) (x := z)
    (a := 𝔖.D.spacingAt z) (M := S.L ^ 𝔖.D'.toDomSeq.sc z) hU (S.spacing_monotone (Nat.zero_le _))
    (Nat.pow_pos S.L_pos) hβ.le hβ₁ hε fun μ y hy ↦ hZ (μ, y) (hmem hz μ y hy)
  have hZY (z : Site S.size) (hz : z ∈ 𝔖.Y) : unitNorm U Z (𝔖.D.spacingAt z) z ≤ h * ((C₁ + 1) * ϑ) := by
    have haz := (𝔖.D.spacingAt_pos z).le
    have h₁ := unitNorm_add_le (U := U) (c := Z - (h : ℂ) • B) (c' := (h : ℂ) • B) (x := z) haz
    rw [sub_add_cancel] at h₁
    have h₂ := unitNorm_smul_le (U := U) (c := B) (x := z) haz (h : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hh.le] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hB z hz) hh.le
    have h₄ := (hcrude hz).1
    push_cast at h₄
    linarith only [h₁, h₂, h₃, h₄, hεz z hz]
  have hZx : HasModulusAt β U Z a M x (h * ((K + 1) * (m + φ))) := by
    have h₁ := hcrude hx
    rw [← ha, ← hM] at h₁
    have h₂ := h₁.add ha₀.le (hBx.smul ha₀.le (h : ℂ))
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hh.le] at h₂
    refine h₂.mono ?_
    have h₃ : 4 * (a / S.spacing 0) ^ 2 * (M : ℝ) * ε ≤ h * m := by rw [hM]; push_cast; exact hεx
    have h₄ : 0 ≤ h * φ := by positivity
    linarith only [h₃, h₄]
  have hZϑ : h * ((C₁ + 1) * ϑ) ≤ (C₁ + 1) * ϑ := mul_le_of_le_one_left (by positivity) hh₁
  have hZp := hnear (c := Z) (q := h * ((C₁ + 1) * ϑ)) (by positivity) hZY hZ0
  have c₄ := HasModulusAt.movedForm_sub_right (X := Z) (Y := Dc) (q₂ := F * (h * ((C₁ + 1) * ϑ)))
    (k := φ + 600000000 * (h * (m + φ))) hU ha₀ hκ₀ hκ₁ hM₀ hMa hβ hβ₁ (by positivity) hZx
    (by
      have h₁ := hZY x hx
      rw [← ha] at h₁
      linarith only [h₁, hZϑ, hsum₁, hsum, hCHϑ, hFϑ]) (by positivity)
    (by
      have h₁ := mul_le_mul_of_nonneg_left hZϑ hF₀.le
      linarith only [h₁, hsum, hCHϑ, hFϑ]) hZp
    (hDcs has ((hHp x hxM).trans hqA) (by
      have h₁ := hD x hx
      rw [← ha] at h₁
      linarith only [h₁, hsum₁, hϑ]))
    (fun p hp ↦ hDcs hκs ((unitNorm_mul_unit_le' hκ₀.le hκ₁).trans
      ((mul_le_of_le_one_left (unitNorm_nonneg ha₀.le) hκ₁).trans ((hHp p hp).trans hqA))) (hDp p hp))
    (by positivity) c₃.2
  -- the sum
  have c₅ := (c₄.add ha₀.le c₃).congr (c' := D') fun μ y hy ↦ by
    rw [sub_add_cancel]; exact hD' μ y hy
  refine c₅.mono ?_
  have h₁ : F * ((C₁ + 1) * ϑ) ≤ 1 := by linarith only [hsum, hFϑ, hCHϑ]
  have h₂ : φ + 600000000 * (h * (m + φ)) ≤ 600000001 * (m + φ) := by
    have h₃ := mul_le_mul_of_nonneg_right hh₁ (by positivity : 0 ≤ m + φ)
    linarith only [h₃, hm]
  have h₃ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ h * (φ + 600000000 * (h * (m + φ))))
  have h₄ := mul_le_mul_of_nonneg_left h₂ hh.le
  linarith only [h₃, h₄]

end CoreLean.WilsonLoop.LocalisedSetting

end

end
