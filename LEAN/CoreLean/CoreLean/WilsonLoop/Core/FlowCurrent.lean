module

public import CoreLean.WilsonLoop.Core.CurrentTwoForms
public import CoreLean.WilsonLoop.Core.MinimiserCurrent
public import CoreLean.WilsonLoop.Core.SegmentForm
public import CoreLean.WilsonLoop.Core.StepWordExpansion

/-!
# The current of the configuration of the flow

Core, `lem:collar-flow`, "The continuity argument": the second condition of `eq:base` for the
configuration `e^{ia₀𝔶}W₀` which on `Y'` is a gauge transform of a minimiser.  At the bonds all of
whose plaquettes lie in `Y'` the current is that of the minimiser, by covariance.  At the other
bonds the spacing is `a₀`, and the current differs from that of the base `W₀` by the size of `𝔶`.

## Main statements

* `CoreLean.WilsonLoop.pow_three_mul_norm_current_expMul_sub_le`: the change of the current by a
  small form, in the unit `a₀`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_current_expMul_le`.

## References

* Core `lem:collar-flow`, `eq:current-remainder`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Blocks AverageHolo RetainedVariational SmallFieldBlocks SequenceIndex LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The norm `N(c; x)` in the unit `a₀`** is at most six times a bound of `a₀‖c‖`. -/
theorem unitNorm_spacing_zero_le_six_mul {U : Config N S.size} (hU : IsGField G U)
    {c : Form1 N S.size} {q : ℝ} (hq : 0 ≤ q) (hc : ∀ μ y, S.spacing 0 * ‖c μ y‖ ≤ q)
    (x : Site S.size) : unitNorm U c (S.spacing 0) x ≤ 6 * q := by
  have ha : 0 < S.spacing 0 := S.spacing_pos 0
  have hac : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have han : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h := unitNorm_le_two_mul_of_forall (U := U) (c := c) (a := S.spacing 0) (q := 3 * q) (x := x)
    ha (by positivity) fun μ ν ↦ by
      have h₁ : S.spacing 0 * ‖Dfw (S.spacing 0 : ℂ) U ν (c μ) x‖ ≤
          ‖c μ (x + unit S.size ν)‖ + ‖c μ x‖ := by
        have h₂ := hU.norm_mul_norm_Dfw_le (a := (S.spacing 0 : ℂ)) hac ν (c μ) x
        rwa [han] at h₂
      have h₃ := mul_le_mul_of_nonneg_left h₁ ha.le
      have h₄ := hc μ x
      have h₅ := hc μ (x + unit S.size ν)
      rw [pow_two, mul_assoc]
      linarith only [h₃, h₄, h₅]
  linarith only [h]

/-- **The change of the current by a small form, in the unit `a₀`** (Core, `eq:current-expansion`,
`eq:current-remainder`): let `W` be the move `e^{ia₀A}U` of a gauge field, on the bonds of a set
`D`, with `a₀‖A‖ ≤ ϑ` there.  If `a₀‖c‖ ≤ σ` on the bonds of `D`, then the currents of `e^{ia₀c}W`
and `W` at an inner bond of `D` differ by at most `(38 + 12288N)σa₀⁻³`. -/
theorem pow_three_mul_norm_current_expMul_sub_le (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    {U W : Config N S.size} (hU : IsGField G U) {D : Finset (Site S.size)} {A c : Form1 N S.size}
    {ϑ σ t : ℝ} (hW : EqOnBondsIn D W (expMul (S.spacing 0 : ℂ) A U))
    (hAc : ∀ b ∈ bondsIn D, A b.1 b.2 ∈ G.lieC) (hcc : ∀ b ∈ bondsIn D, c b.1 b.2 ∈ G.lieC)
    (hϑ : 0 ≤ ϑ) (hA : ∀ b ∈ bondsIn D, S.spacing 0 * ‖A b.1 b.2‖ ≤ ϑ)
    (hσ : 0 ≤ σ) (hc : ∀ b ∈ bondsIn D, S.spacing 0 * ‖c b.1 b.2‖ ≤ σ)
    {μ : Fin 4} {x : Site S.size} (hb : (μ, x) ∈ innerBondsIn D)
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs (((plaq U ν μ y : (Mat)ˣ) : Mat) - 1) ≤ t)
    (htN : Real.sqrt N * t ≤ 1 / 512) (hϑ₁ : 6 * ϑ ≤ 1 / 512)
    (htϑ : t + 10 * (6 * ϑ) ≤ 1 / (48 * Real.sqrt N))
    (hσ₁ : 2 * (6 * σ) ≤ 1 / (48 * Real.sqrt N)) :
    S.spacing 0 ^ 3 * ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) c W) μ x -
      current (S.spacing 0 : ℂ) hG W μ x‖ ≤ (38 + 12288 * N) * σ := by
  classical
  have ha : 0 < S.spacing 0 := S.spacing_pos 0
  have hac : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have han : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  -- the forms, cut off outside the bonds of `D`
  obtain ⟨A', hA'⟩ : ∃ A' : Form1 N S.size,
    A' = fun ν y ↦ if (ν, y) ∈ bondsIn D then A ν y else 0 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : Form1 N S.size,
    c' = fun ν y ↦ if (ν, y) ∈ bondsIn D then c ν y else 0 := ⟨_, rfl⟩
  have hA'D {b : Fin 4 × Site S.size} (hbD : b ∈ bondsIn D) : A' b.1 b.2 = A b.1 b.2 := by
    rw [hA']; exact ite_eq_left hbD
  have hc'D {b : Fin 4 × Site S.size} (hbD : b ∈ bondsIn D) : c' b.1 b.2 = c b.1 b.2 := by
    rw [hc']; exact ite_eq_left hbD
  have hA's (ν : Fin 4) (y : Site S.size) : S.spacing 0 * ‖A' ν y‖ ≤ ϑ := by
    by_cases hbD : (ν, y) ∈ bondsIn D
    · exact (congrArg (fun Z : Mat ↦ S.spacing 0 * ‖Z‖) (hA'D hbD)).trans_le (hA (ν, y) hbD)
    · have h : A' ν y = 0 := by rw [hA']; exact ite_eq_right hbD
      rw [h, norm_zero, mul_zero]; exact hϑ
  have hc's (ν : Fin 4) (y : Site S.size) : S.spacing 0 * ‖c' ν y‖ ≤ σ := by
    by_cases hbD : (ν, y) ∈ bondsIn D
    · exact (congrArg (fun Z : Mat ↦ S.spacing 0 * ‖Z‖) (hc'D hbD)).trans_le (hc (ν, y) hbD)
    · have h : c' ν y = 0 := by rw [hc']; exact ite_eq_right hbD
      rw [h, norm_zero, mul_zero]; exact hσ
  have hnA (y : Site S.size) : unitNorm U A' (S.spacing 0) y ≤ 6 * ϑ :=
    unitNorm_spacing_zero_le_six_mul hU hϑ hA's y
  have hnc (y : Site S.size) : unitNorm U c' (S.spacing 0) y ≤ 6 * σ :=
    unitNorm_spacing_zero_le_six_mul hU hσ hc's y
  -- the two configurations on the bonds of `D`
  have hE₀ : EqOnBondsIn D W (expMul (S.spacing 0 : ℂ) A' U) := fun b hbD ↦ by
    rw [hW b hbD, expMul, expMul, hA'D hbD]
  have hE₁ : EqOnBondsIn D (expMul (S.spacing 0 : ℂ) c W)
      (expMul (S.spacing 0 : ℂ) c' (expMul (S.spacing 0 : ℂ) A' U)) := fun b hbD ↦ by
    change expU ((Complex.I * (S.spacing 0 : ℂ)) • c b.1 b.2) * W b.1 b.2 =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • c' b.1 b.2) * expMul (S.spacing 0 : ℂ) A' U b.1 b.2
    rw [hE₀ b hbD, hc'D hbD]
  have e₀ : current (S.spacing 0 : ℂ) hG W μ x = current (S.spacing 0 : ℂ) hG
      (expMul (S.spacing 0 : ℂ) 0 (expMul (S.spacing 0 : ℂ) A' U)) μ x := by
    rw [expMul_zero_left]
    exact current_congr_of_eqOnBondsIn (S.spacing 0 : ℂ) hG hE₀ hb
  have e₁ : current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) c W) μ x =
      current (S.spacing 0 : ℂ) hG
        (expMul (S.spacing 0 : ℂ) c' (expMul (S.spacing 0 : ℂ) A' U)) μ x :=
    current_congr_of_eqOnBondsIn (S.spacing 0 : ℂ) hG hE₁ hb
  have h₁ := pow_mul_norm_current_expMul_sub_le (U := U) (A := A') (c := c') (c' := 0)
    (a := S.spacing 0) (τ := 6 * ϑ) (m := 6 * σ) (t := t) (κ := 6 * σ) (x := x) (μ := μ) (D := D)
    hG hGc hU le_rfl (fun b hbD ↦ (hA'D hbD).symm ▸ hAc b hbD)
    (fun b hbD ↦ (hc'D hbD).symm ▸ hcc b hbD) (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem) hb
    (fun _ _ y _ ↦ hnA y) (fun _ _ y _ ↦ hnc y)
    (fun _ _ y _ ↦ unitNorm_zero.trans_le (by positivity))
    (fun _ _ y _ ↦ by rw [sub_zero]; exact hnc y)
    (fun ν hν y hy ↦ by rw [div_self ha.ne', one_pow, mul_one]; exact hP ν hν y hy)
    htN hϑ₁ htϑ hσ₁
  rw [sub_zero] at h₁
  -- the second order operator at the move of the gauge field
  have h₂ := pow_mul_norm_Ds2_D1_expMul_sub_le (U := U) (A := A') (H := c') (μ := μ) (x := x)
    (a := S.spacing 0) (τ := 6 * ϑ) (k := 6 * σ) hU le_rfl (hϑ₁.trans (by norm_num))
    (fun _ _ y _ ↦ hnA y) (fun _ _ y _ ↦ hnc y)
  have h₃ : S.spacing 0 ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U c') μ x‖ ≤
      32 * σ := by
    have h := hU.norm_pow_three_mul_norm_Ds2_D1_le (a := (S.spacing 0 : ℂ)) (A := c') (M := σ) hac hσ
      (fun ν y ↦ by rw [han]; exact hc's ν y) μ x
    rwa [han] at h
  have h₄ := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add
    (Ds2 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A' U)
      (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A' U) c') μ x)
    (Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U c') μ x)) (pow_pos ha 3).le
  rw [mul_add] at h₄
  have h₅ : 276 * (6 * ϑ) * (6 * σ) ≤ 276 * (1 / 512) * (6 * σ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϑ₁ (by norm_num)) (by positivity)
  rw [e₁, e₀]
  refine h₁.trans ?_
  linarith only [h₂, h₃, h₄, h₅, hσ]

/-- **The current of the configuration of the flow** (Core, `lem:collar-flow`, "The continuity
argument"; the second condition of `eq:base`): there are `ϑ > 0`, `C` and `ϱ`, depending on `G`, on
the numbers of `thm:minimiser` and `thm:background-field` and on the numbers `ν`, with the following
property.  Let `W₀ = e^{ia₀𝐒₀}U` be a base with the constant `τ₀` in a localised setting, where `U`
is regular with the constant `t ≤ ϑ`.  Let `a₀‖𝐒₀‖ ≤ ϑ` on the bonds of `X`, and let `𝔶` be a form
with values in `𝔤^c` and `a₀‖𝔶‖ ≤ σ ≤ ϑ` on the bonds of `X` which start in `Y'^+`.  If on `Y'` the
configuration `e^{ia₀𝔶}W₀` is the transform `U_{Y'}(𝖣)^g` of the minimiser at data which are a move
of the averages of `U` by at most `η ≤ ϑ`, with `‖Ad_{g(x)}‖ ≤ 4`, then
`b(x)³‖J(e^{ia₀𝔶}W₀)(x)‖ ≤ C(t + η) + τ₀ + Cσ` at every site of `Y'`. -/
theorem HasSupportMovedMinimiser.exists_current_expMul_le [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
    (hL : 3 ≤ L) {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) {ν : FlowNumbers}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) :
    ∃ ϑ C ϱ : ℝ, 0 < ϑ ∧ 0 ≤ C ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), 2 ≤ S.mT → K.Fits 𝔖.D' → 1 ≤ R * S.L ^ e →
      ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, U ∈ regularFields 𝔖.D 𝔖.X hG t →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {τ₀ : ℝ} {A₀ : Form1 N S.size} {W₀ : Config N S.size},
      IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig A₀ W₀ →
      (∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * ‖A₀ b.1 b.2‖ ≤ ϑ) →
      ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ ϑ → ∀ {y : Form1 N S.size},
      (∀ b ∈ bondsIn 𝔖.X, y b.1 b.2 ∈ G.lieC) →
      (∀ b ∈ bondsIn 𝔖.X, b.2 ∈ 𝔖.plusSites → S.spacing 0 * ‖y b.1 b.2‖ ≤ σ) →
      ∀ {η : ℝ}, 0 ≤ η → η ≤ ϑ → ∀ {V : ComplexData N S},
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
        (Z.data.toComplex i) η (V i)) →
      ∀ {g : Site S.size → (Mat)ˣ}, (∀ x ∈ 𝔖.Y, g x ∈ G.complexified) →
      (∀ x ∈ 𝔖.Y, ∀ B : Mat, ‖Ad (g x) B‖ ≤ 4 * ‖B‖) →
      EqOnBondsIn 𝔖.Y (expMul (S.spacing 0 : ℂ) y W₀) ((𝔖.D'.minimiserAt hG 𝔖.Y Z V).gauge g) →
      ∀ x ∈ 𝔖.Y, 𝔖.D'.spacingAt x ^ 3 *
        ‖fun μ ↦ current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y W₀) μ x‖ ≤
          C * (t + η) + τ₀ + C * σ := by
  classical
  obtain ⟨ϑ₁, C₁, ϱ, hϑ₁, hC₁, hmin⟩ := hS.exists_current_minimiserAt_le hL hK hν₀ hν₁ hνr hνb
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min ϑ₁ (1 / 3072))
    (min (1 / (512 * Real.sqrt N * (L : ℝ) ^ 2)) (1 / (48 * Real.sqrt N * ((L : ℝ) ^ 2 + 60)))) :=
    ⟨_, rfl⟩
  have hϑp : 0 < ϑ := by rw [hϑ]; positivity
  have hϑ' := hϑ.le
  simp only [le_min_iff] at hϑ'
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hϑ'
  have h₃' : Real.sqrt N * ((L : ℝ) ^ 2 * ϑ) ≤ 1 / 512 := by
    have h := (le_div_iff₀' (by positivity)).1 h₃
    rw [le_div_iff₀ (by norm_num)]
    linarith only [h]
  have h₄' : (L : ℝ) ^ 2 * ϑ + 60 * ϑ ≤ 1 / (48 * Real.sqrt N) := by
    have h := (le_div_iff₀' (by positivity)).1 h₄
    rw [le_div_iff₀ (by positivity)]
    linarith only [h]
  refine ⟨ϑ, 4 * C₁ + (38 + 12288 * N), ϱ, hϑp, by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hmT hfit hRM hϱ hM hR' heM₁ hsupp t ht htϑ U hU Z hZ τ₀ A₀ W₀ hbase hA₀
    σ hσ hσϑ y hyc hy η hη hηϑ V hV g hg hgA hE x hx
  obtain rfl : S.L = L := hfit.L_eq
  have hsp : 0 < 𝔖.D'.spacingAt x ^ 3 := pow_pos (𝔖.D'.spacingAt_pos x) 3
  have hJ₀ := hbase.current_le x hx
  have hτ₀ : 0 ≤ τ₀ := (mul_nonneg hsp.le (norm_nonneg _)).trans hJ₀
  have htη : 0 ≤ t + η := add_nonneg ht hη
  have hrhs : 0 ≤ (4 * C₁ + (38 + 12288 * N)) * (t + η) + τ₀ + (4 * C₁ + (38 + 12288 * N)) * σ := by
    positivity
  rw [← le_div_iff₀' hsp]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (le_div_iff₀' hsp).2 ?_
  by_cases hb : (μ, x) ∈ innerBondsIn 𝔖.Y
  · -- a bond all of whose plaquettes lie in `Y'`
    obtain ⟨g', hg'⟩ : ∃ g' : Site S.size → (Mat)ˣ, g' = fun z ↦ if z ∈ 𝔖.Y then g z else 1 :=
      ⟨_, rfl⟩
    have hg'Y {z : Site S.size} (hz : z ∈ 𝔖.Y) : g' z = g z := by rw [hg']; exact ite_eq_left hz
    have hg'c (z : Site S.size) : g' z ∈ G.complexified := by
      by_cases hz : z ∈ 𝔖.Y
      · rw [hg'Y hz]; exact hg z hz
      · have h : g' z = 1 := by rw [hg']; exact ite_eq_right hz
        rw [h]; exact one_mem G.complexified
    have hE' : EqOnBondsIn 𝔖.Y (expMul (S.spacing 0 : ℂ) y W₀)
        ((𝔖.D'.minimiserAt hG 𝔖.Y Z V).gauge g') := fun b hbY ↦ by
      obtain ⟨h₅, h₆⟩ := mem_bondsIn.1 hbY
      rw [hE b hbY, Config.gauge, Config.gauge, hg'Y h₅, hg'Y h₆]
    have e₁ : current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y W₀) μ x =
        Ad (g x) (current (S.spacing 0 : ℂ) hG (𝔖.D'.minimiserAt hG 𝔖.Y Z V) μ x) := by
      have h := current_congr_of_eqOnBondsIn (S.spacing 0 : ℂ) hG hE' hb
      rw [current_gauge (S.spacing 0 : ℂ) hG (𝔖.D'.minimiserAt hG 𝔖.Y Z V) hg'c] at h
      exact h.trans (congrArg (fun u : (Mat)ˣ ↦
        Ad u (current (S.spacing 0 : ℂ) hG (𝔖.D'.minimiserAt hG 𝔖.Y Z V) μ x)) (hg'Y hx))
    have h₅ := hmin 𝔖 hmT hfit hϱ hM hR' hsupp ht (htϑ.trans h₁) hU hZ hη (hηϑ.trans h₁) hV hb
    have h₆ := mul_le_mul_of_nonneg_left
      (hgA x hx (current (S.spacing 0 : ℂ) hG (𝔖.D'.minimiserAt hG 𝔖.Y Z V) μ x)) hsp.le
    rw [e₁]
    have h₇ : 0 ≤ (38 + 12288 * (N : ℝ)) * (t + η) := by positivity
    have h₈ : 0 ≤ (4 * C₁ + (38 + 12288 * (N : ℝ))) * σ := by positivity
    linarith only [h₅, h₆, h₇, h₈, hτ₀]
  · -- at the other bonds the spacing is `a₀`
    have hR₂ : 0 < K.R₂ := by have := K.twentyOne_mul_le_R₂; omega
    have hsc : 𝔖.D'.toDomSeq.sc x = 0 := by
      by_contra hsc
      have hxΩ : x ∈ 𝔖.D'.Ω 1 := (𝔖.D'.toDomSeq.mem_iff x 1).2 (Nat.one_le_iff_ne_zero.2 hsc)
      refine hb (innerBondsIn_mono (fun z hz ↦ ?_)
        (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ))
      obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
      exact hsupp.toSupport.mem_of_dinf_le_one hR₂ hxΩ (mem_singleton.1 hw ▸ hzw)
    have hspx : 𝔖.D'.spacingAt x = S.spacing 0 := congrArg S.spacing hsc
    obtain ⟨D, hD⟩ : ∃ D : Finset (Site S.size), D = siteNbhd {x} 1 := ⟨_, rfl⟩
    have hbD : (μ, x) ∈ innerBondsIn D := by
      rw [hD]; exact mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ
    have hDx {z : Site S.size} (hz : z ∈ D) : dinf z x ≤ 1 := by
      rw [hD] at hz
      obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
      exact mem_singleton.1 hw ▸ hzw
    have hDX : D ⊆ 𝔖.X := fun z hz ↦ 𝔖.unitCube_subset x hx
      (DomainSeq.mem_unitCube_of_dinf_le_succ ((hDx hz).trans (Nat.le_add_left 1 _)))
    have hDplus : D ⊆ 𝔖.plusSites := fun z hz ↦ LocalisedSetting.mem_plusSites.2
      ⟨hDX hz, (infDinf_le hx).trans (by exact_mod_cast hDx hz)⟩
    have hXb := bondsIn_mono hDX
    have hq : S.spacing 0 / 𝔖.D.spacingAt x ≤ 1 :=
      (div_le_one (𝔖.D.spacingAt_pos x)).2 (S.spacing_monotone (Nat.zero_le _))
    have hq₀ : 0 ≤ S.spacing 0 / 𝔖.D.spacingAt x :=
      div_nonneg (S.spacing_pos 0).le (𝔖.D.spacingAt_pos x).le
    have hL₁ : (S.L : ℝ) ^ 2 * t ≤ (S.L : ℝ) ^ 2 * ϑ := mul_le_mul_of_nonneg_left htϑ (by positivity)
    have hdiff := pow_three_mul_norm_current_expMul_sub_le (U := (U.extend 1).toConfig) (W := W₀)
      (D := D) (A := A₀) (c := y) (ϑ := ϑ) (σ := σ) (t := (S.L : ℝ) ^ 2 * t) (μ := μ) (x := x)
      hG (GaugeGroup.carrier_le_complexified G) (U.extend 1).isGField_toConfig
      (hbase.eq.mono hDX) (fun b hbd ↦ hbase.form_mem b (hXb hbd)) (fun b hbd ↦ hyc b (hXb hbd))
      hϑp.le (fun b hbd ↦ hA₀ b (hXb hbd)) hσ
      (fun b hbd ↦ hy b (hXb hbd) (hDplus (mem_bondsIn.1 hbd).1)) hbD
      (fun ν hν z hz ↦ by
        have hzX : plaqCorners z ν μ ⊆ 𝔖.X := ((mem_insert.1 hz).elim
          (fun h ↦ h ▸ (mem_innerBondsIn.1 hbD ν hν).1)
          fun h ↦ (mem_singleton.1 h) ▸ (mem_innerBondsIn.1 hbD ν hν).2).trans hDX
        have hxz : x ∈ plaqCorners z ν μ := by
          rcases mem_insert.1 hz with rfl | h
          · simp [plaqCorners]
          · rw [mem_singleton.1 h]; simp [plaqCorners]
        refine (𝔖.D.plaqDev_extend_le_of_mem_plaqCorners hG ht hU 1 hRM hν hzX hxz).trans ?_
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq₀ hq))
      ((mul_le_mul_of_nonneg_left hL₁ hN.le).trans h₃') (by linarith only [h₂])
      (by linarith only [hL₁, h₄'])
      (by
        have h : 12 * σ ≤ (S.L : ℝ) ^ 2 * ϑ + 60 * ϑ := by
          have h₅ : 0 ≤ (S.L : ℝ) ^ 2 * ϑ := by positivity
          linarith only [hσϑ, h₅, hσ]
        linarith only [h, h₄'])
    have hJμ : S.spacing 0 ^ 3 * ‖current (S.spacing 0 : ℂ) hG W₀ μ x‖ ≤ τ₀ := by
      have h := (mul_le_mul_of_nonneg_left
        (norm_le_pi_norm (fun μ ↦ current (S.spacing 0 : ℂ) hG W₀ μ x) μ) hsp.le).trans hJ₀
      rwa [hspx] at h
    have h₅ := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add
      (current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y W₀) μ x)
      (current (S.spacing 0 : ℂ) hG W₀ μ x)) (pow_pos (S.spacing_pos 0) 3).le
    rw [mul_add] at h₅
    rw [hspx]
    have h₆ : 0 ≤ (4 * C₁ + (38 + 12288 * (N : ℝ))) * (t + η) := by positivity
    have h₇ : 0 ≤ 4 * C₁ * σ := by positivity
    linarith only [h₅, hdiff, hJμ, h₆, h₇]

end CoreLean.WilsonLoop
