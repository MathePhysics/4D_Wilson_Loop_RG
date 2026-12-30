module

public import CoreLean.WilsonLoop.Core.ChainExcess
public import CoreLean.WilsonLoop.Core.SegmentMove

/-!
# The excess of the third configuration along the segment to its real pairs

Core, `prop:chain-membership`(iii) with `prop:chain-excess`: the second link is a holomorphic family of flows over one gauge field `U`, and the third configuration is known at the point `i` of the family, as a move with a bound of the currents.  With the linear continuation of its form
(`segmentForm`) the family has at every point of the segment from `-i` to `i` an excess against its argument, given by explicit forms and with one bound.

## Main statements

* `DomainSeq.IsCurrentMove.isExcessOn_segment`.

## References

* Core `def:evaluation-pairs`, `prop:chain-membership`, `prop:chain-excess`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {T X₁ X : Finset (Site S.size)}

/-- **The excess along the segment** (Core, `prop:chain-membership`(iii), `prop:chain-excess`): `c₁ = (e^{ia₀H}V₂)^k` is a move with a bound `t` of the form and of the current over `V₂ = (e^{ia₀𝔶₁}W₁)^u`, where `𝔶₁` is the field of the flow of a link with the base `W₁`.  Let `𝔶` be the field of
the flow of the same link with another base `W₀` over the same gauge field, and `𝔄` a small form.  Then for `z` on the segment from `-i` to `i` the form `𝔡` with `e^{ia₀𝔡} = e^{ia₀(Ad_u⁻¹H)_z}e^{ia₀𝔶}e^{-ia₀𝔄}` has an excess against `e^{ia₀𝔄}W₀`. -/
theorem DomainSeq.IsCurrentMove.isExcessOn_segment {V₂ c₁ : Config N S.size} {t s : Site S.size → ℝ} {H 𝔄 y₁ y : Form1 N S.size} {k u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {M t₁ β : ℝ} {hG : G.LieInput} {e' R' : ℕ} [NeZero R'] {he' : e' ≤ S.mT}
    {e'' R'' : ℕ} {he'' : e'' ≤ S.mT} {𝔖 : LocalisedSetting he'' R'' he' R'} {ν : FlowNumbers} {Cfl cg t₀ τ₀ : ℝ} {Cβ : ℝ → ℝ} {V : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {I₁ I : FlowArgument N S} {g₁ g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {σ : Site S.size → ℝ} (h : D.IsCurrentMove hG T V₂ t H k c₁) (hfl₁ : 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Z t₀ τ₀ I₁ y₁ g₁) (hfl : 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Z t₀ τ₀ I y g) (hbase₁ : IsBaseRep 𝔖 hG ν.βd τ₀ (V.extend 1).toConfig I₁.form I₁.config)
    (hbase : IsBaseRep 𝔖 hG ν.βd τ₀ (V.extend 1).toConfig I.form I.config) (hGc : G.carrier ≤ G.complexified) (hRM : S.L ≤ R'' * S.L ^ e'') (hRM' : S.L ≤ R * S.L ^ e) (ht₀ : 0 ≤ t₀) (hV : V ∈ regularFields 𝔖.D 𝔖.X hG t₀) (hrate : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl)
    (hCβ : 0 ≤ Cβ β) (hβ : 0 < β) (hβd : β ≤ ν.βd) (hβ₁ : β ≤ 1) (hXT : ∀ x ∈ X₁, ∀ μ, (μ, x) ∈ bondsIn T) (hXX₁ : ∀ x ∈ X, ∀ μ, (μ, x) ∈ bondsIn X₁) (hX : ∀ x ∈ X₁, ∀ x', d1 x x' ≤ S.L ^ 𝔖.D.toDomSeq.sc x → x' ∈ 𝔖.Y)
    (hD : ∀ x ∈ X₁, D.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x) (hV₂ : EqOnBondsIn T V₂ ((expMul (S.spacing 0 : ℂ) y₁ I₁.config).gauge u)) (hTX : T ⊆ 𝔖.X) (hT : ∀ b ∈ bondsIn T, S.spacing 0 * ‖y₁ b.1 b.2‖ < 1 / 4 ∧ S.spacing 0 * ‖I₁.form b.1 b.2‖ < 1 / 4)
    (hu : ∀ x, u x ∈ G.lieCStabilizer) (hM : 1 ≤ M) (hAd : ∀ x ∈ X₁, ∀ Z, ‖Ad (u x)⁻¹ Z‖ ≤ M * ‖Z‖) (h𝔄c : ∀ b ∈ bondsIn X, 𝔄 b.1 b.2 ∈ G.lieC) (h𝔄 : ∀ x ∈ X, unitNorm (V.extend 1).toConfig 𝔄 (D.spacingAt x) x ≤ 1 / 4096)
    (hσ₁ : ∀ x ∈ X₁, ∀ x' ∈ 𝔖.Y, d1 x' x ≤ S.L ^ 𝔖.D.toDomSeq.sc x → 𝔖.linkSource ν.rate β (V.extend 1).toConfig I₁.move I₁.exponent x' ≤ σ x)
    (hσ : ∀ x ∈ X₁, ∀ x' ∈ 𝔖.Y, d1 x' x ≤ S.L ^ 𝔖.D.toDomSeq.sc x → 𝔖.linkSource ν.rate β (V.extend 1).toConfig I.move I.exponent x' ≤ σ x)
    (hτ₀ : 0 ≤ τ₀) (htτ : 4096 * (S.L : ℝ) ^ 2 * Real.sqrt N * (t₀ + τ₀) ≤ 1) (hσs : ∀ x ∈ X₁, 4096 * (S.L : ℝ) ^ 2 * Real.sqrt N * (t₀ + τ₀ + (Cfl + Cβ β) * σ x) ≤ 1) (ht : ∀ x ∈ X₁, t x ≤ t₁) (ht₁ : 12302 * N * (S.L : ℝ) ^ 2 * M * t₁ ≤ 1 / 4096)
    (hts : ∀ x ∈ X, t x ≤ s x) (hts' : ∀ b ∈ innerBondsIn X, ∀ μ ≠ b.1, t (b.2 - unit _ μ) ≤ s b.2) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    D.IsExcessOn hG X β (V.extend 1).toConfig (expMul (S.spacing 0 : ℂ) 𝔄 I.config) I.config
      (fun x ↦ 8 * (12302 * N * (S.L : ℝ) ^ 2 * M * t x + (Cfl + Cβ β) * σ x + unitNorm (V.extend 1).toConfig 𝔄 (D.spacingAt x) x) + 5125 * N * ((Cfl + Cβ β) * σ x) + 2 * (12302 * N * (S.L : ℝ) ^ 2 * M * s x))
      (excessForm S 1 (segmentForm (AdF1 (fun x ↦ (u x)⁻¹) H) (r * Complex.I)) y 𝔄)
      (.ofMove (S.spacing 0 : ℂ) hG (V.extend 1).toConfig I.config y + moveEntryForms S hG (excessForm S 1 (segmentForm (AdF1 (fun x ↦ (u x)⁻¹) H) (r * Complex.I)) y 𝔄) (expMul (S.spacing 0 : ℂ) 𝔄 I.config) y I.config) := by
  have hself (x : Site S.size) : d1 x x ≤ S.L ^ 𝔖.D.toDomSeq.sc x := by simp [d1, cd_zero]
  have hXY : X₁ ⊆ 𝔖.Y := fun x hx ↦ hX x hx x (hself x)
  have hXX : X₁ ⊆ 𝔖.X := hXY.trans 𝔖.Y_subset_X
  have hXs : X ⊆ X₁ := fun x hx ↦ (mem_bondsIn.1 (hXX₁ x hx 0)).1
  have hU := (V.extend 1).isGField_toConfig
  have ha (x : Site S.size) : S.spacing 0 ≤ 𝔖.D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  have hle {x : Site S.size} (hx : x ∈ X₁) : D.spacingAt x ≤ 𝔖.D.spacingAt x := S.spacing_monotone (hD x hx)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hNs : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 hN
  have hNN : Real.sqrt N ≤ N := Real.sqrt_le_self_iff.2 (.inr hN)
  -- the sizes of the two flows and of the two bases
  have hflow₁ {x : Site S.size} (hx : x ∈ X₁) : unitNorm (V.extend 1).toConfig y₁ (𝔖.D.spacingAt x) x ≤ (Cfl + Cβ β) * σ x :=
    (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans (hfl₁.unitNorm_add_unitHolder_le hrate hCfl hβ hβd (hXY hx) (hσ₁ x hx))
  have hflow {x : Site S.size} (hx : x ∈ X₁) : unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ (Cfl + Cβ β) * σ x :=
    (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans (hfl.unitNorm_add_unitHolder_le hrate hCfl hβ hβd (hXY hx) (hσ x hx))
  have hq₀ {x : Site S.size} (hx : x ∈ X₁) : 0 ≤ (Cfl + Cβ β) * σ x := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans (hflow hx)
  have hsum {x : Site S.size} (hx : x ∈ X₁) : t₀ + τ₀ + (Cfl + Cβ β) * σ x ≤ 1 / (4096 * (S.L : ℝ) ^ 2 * Real.sqrt N) := (le_div_iff₀' (by positivity)).2 (hσs x hx)
  have hLN : (1 : ℝ) / (4096 * (S.L : ℝ) ^ 2 * Real.sqrt N) ≤ 1 / 4096 := one_div_le_one_div_of_le (by norm_num) (by
    have := one_le_mul_of_one_le_of_one_le hL₂ hNs
    linarith only [this])
  have hsum₀ : t₀ + τ₀ ≤ 1 / (4096 * (S.L : ℝ) ^ 2 * Real.sqrt N) := (le_div_iff₀' (by positivity)).2 htτ
  have hτ₀' : τ₀ ≤ 1 / 4096 := by linarith only [hsum₀, hLN, ht₀]
  have hq {x : Site S.size} (hx : x ∈ X₁) : (Cfl + Cβ β) * σ x ≤ 1 / 4096 := by linarith only [hsum hx, hLN, ht₀, hτ₀]
  have hA {J : FlowArgument N S} {c : Form1 N S.size} (hb : IsBaseRep 𝔖 hG ν.βd τ₀ (V.extend 1).toConfig J.form J.config) {x : Site S.size} (hx : x ∈ X₁) (hc : unitNorm (V.extend 1).toConfig c (𝔖.D.spacingAt x) x ≤ (Cfl + Cβ β) * σ x) :
      unitNorm (V.extend 1).toConfig (movedForm (S.spacing 0) c J.form) (D.spacingAt x) x ≤ 1 / (1024 * (S.L : ℝ) ^ 2 * Real.sqrt N) := by
    have h₁ := unitNorm_movedForm_le hU (ha x) (hc.trans ((hq hx).trans (by norm_num))) ((hb.unitNorm_le x (hXY hx)).trans (hτ₀'.trans (by norm_num)))
    have h₂ := hb.unitNorm_le x (hXY hx)
    have h₃ : (1 : ℝ) / (1024 * (S.L : ℝ) ^ 2 * Real.sqrt N) = 4 * (1 / (4096 * (S.L : ℝ) ^ 2 * Real.sqrt N)) := by
      field_simp
      norm_num
    refine (unitNorm_mono_unit (D.spacingAt_pos x).le (hle hx)).trans (h₁.trans ?_)
    linarith only [h₂, hc, h₃, hsum hx, ht₀, hq₀ hx, hτ₀]
  have small {c : Form1 N S.size} {x : Site S.size} (hc : unitNorm (V.extend 1).toConfig c (𝔖.D.spacingAt x) x ≤ 1 / 4096) (μ : Fin 4) : S.spacing 0 * ‖c μ x‖ < 1 / 4 :=
    ((mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)).trans ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos x).le μ).trans hc)).trans_lt (by norm_num)
  have hprod {J : FlowArgument N S} {c : Form1 N S.size} (hb : IsBaseRep 𝔖 hG ν.βd τ₀ (V.extend 1).toConfig J.form J.config) {b : Fin 4 × Site S.size} (hbX : b ∈ bondsIn 𝔖.X) (hc : S.spacing 0 * ‖c b.1 b.2‖ < 1 / 4) (hc' : S.spacing 0 * ‖J.form b.1 b.2‖ < 1 / 4) :
      expMul (S.spacing 0 : ℂ) (movedForm (S.spacing 0) c J.form) (V.extend 1).toConfig b.1 b.2 = expMul (S.spacing 0 : ℂ) c J.config b.1 b.2 := by
    rw [expMul, expMul, expU_movedForm hc hc', hb.eq b hbX, expMul, mul_assoc]
  have nsm (Z : Matrix (Fin N) (Fin N) ℂ) : ‖(S.spacing 0 : ℂ) • Z‖ = S.spacing 0 * ‖Z‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
  have hmem {Z : Matrix (Fin N) (Fin N) ℂ} (c : ℂ) (hZ : Z ∈ G.lieC) : c • Z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem c hZ
  have hAc {J : FlowArgument N S} {c : Form1 N S.size} (hb : IsBaseRep 𝔖 hG ν.βd τ₀ (V.extend 1).toConfig J.form J.config) (hcm : ∀ b ∈ bondsIn 𝔖.X, c b.1 b.2 ∈ G.lieC) (hc : ∀ x ∈ X₁, unitNorm (V.extend 1).toConfig c (𝔖.D.spacingAt x) x ≤ (Cfl + Cβ β) * σ x) :
      ∀ b ∈ bondsIn X₁, movedForm (S.spacing 0) c J.form b.1 b.2 ∈ G.lieC := fun b hb' ↦ by
    have hx := (mem_bondsIn.1 hb').1
    rw [movedForm_apply]
    exact hmem _ (psi_mem_lieC hG (hmem _ (hcm b (bondsIn_mono hXX hb'))) (hmem _ (hb.form_mem b (bondsIn_mono hXX hb'))) ((nsm _).trans_lt (small ((hc _ hx).trans (hq hx)) b.1)) ((nsm _).trans_lt (small ((hb.unitNorm_le _ (hXY hx)).trans hτ₀') b.1)))
  -- the numbers
  have hKp : 0 < 12302 * N * (S.L : ℝ) ^ 2 * M := by positivity
  have hKt {x : Site S.size} (hx : x ∈ X₁) : 12302 * N * (S.L : ℝ) ^ 2 * M * t x ≤ 1 / 4096 := (mul_le_mul_of_nonneg_left (ht x hx) hKp.le).trans ht₁
  have hθ₀ : (S.L : ℝ) ^ 2 * t₀ ≤ 1 / (4096 * Real.sqrt N) := by
    have h₁ : t₀ ≤ 1 / (4096 * (S.L : ℝ) ^ 2 * Real.sqrt N) := by linarith only [hsum₀, hτ₀]
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans_eq ?_
    field_simp
  have hτ : (S.L : ℝ) ^ 2 * (1 / (1024 * (S.L : ℝ) ^ 2 * Real.sqrt N)) = 1 / (1024 * Real.sqrt N) := by field_simp
  have hn₁ : Real.sqrt N * ((S.L : ℝ) ^ 2 * t₀) ≤ 1 / 512 := by
    refine (mul_le_mul_of_nonneg_left hθ₀ (Real.sqrt_nonneg _)).trans ?_
    rw [mul_one_div, mul_comm (4096 : ℝ), ← div_div, div_self (by positivity)]
    norm_num
  have hn₂ : (S.L : ℝ) ^ 2 * (1 / (1024 * (S.L : ℝ) ^ 2 * Real.sqrt N)) ≤ 1 / 512 := by
    rw [hτ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hNs])
  have hn₃ : (S.L : ℝ) ^ 2 * t₀ + 10 * ((S.L : ℝ) ^ 2 * (1 / (1024 * (S.L : ℝ) ^ 2 * Real.sqrt N))) ≤ 1 / (48 * Real.sqrt N) := by
    rw [hτ]
    have h₁ : (1 : ℝ) / (48 * Real.sqrt N) - 1 / (4096 * Real.sqrt N) - 10 * (1 / (1024 * Real.sqrt N)) = (1 / 48 - 1 / 4096 - 10 / 1024) * (1 / Real.sqrt N) := by
      field_simp
    have h₂ : 0 ≤ (1 / 48 - 1 / 4096 - 10 / 1024 : ℝ) * (1 / Real.sqrt N) := mul_nonneg (by norm_num) (by positivity)
    linarith only [hθ₀, h₁, h₂]
  have hn₄ : 2 * ((S.L : ℝ) ^ 2 * (3 * (M * t₁))) ≤ 1 / (48 * Real.sqrt N) := by
    have h₁ : 2 * ((S.L : ℝ) ^ 2 * (3 * (M * t₁))) = 6 / 12302 * (12302 * N * (S.L : ℝ) ^ 2 * M * t₁) / N := by
      field_simp
      ring
    rw [h₁, div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ := mul_le_mul_of_nonneg_right ht₁ (by positivity : 0 ≤ 48 * Real.sqrt N)
    linarith only [h₂, hNN, hNs]
  have hP : ∀ μ x, (μ, x) ∈ innerBondsIn X₁ → ∀ ν, ν ≠ μ → ∀ z ∈ ({x, x - unit _ ν} : Finset (Site S.size)),
      hs (((plaq (V.extend 1).toConfig ν μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ (S.L : ℝ) ^ 2 * t₀ * (S.spacing 0 / D.spacingAt x) ^ 2 := fun μ x hb ν' hν' z hz ↦ by
    have hx := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X₁ hb)).1
    have hin := mem_innerBondsIn.1 hb ν' hν'
    have h₁ : hs (((plaq (V.extend 1).toConfig ν' μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ (S.L : ℝ) ^ 2 * t₀ * (S.spacing 0 / 𝔖.D.spacingAt x) ^ 2 := by
      refine 𝔖.D.plaqDev_extend_le_of_mem_plaqCorners hG ht₀ hV 1 (S.L_pos.trans_le hRM) hν' ?_ ?_
      · rcases Finset.mem_insert.1 hz with rfl | hz
        exacts [hin.1.trans hXX, (Finset.mem_singleton.1 hz) ▸ hin.2.trans hXX]
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · simp [plaqCorners]
        · rw [Finset.mem_singleton.1 hz]
          simp [plaqCorners]
    exact h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (S.spacing_pos 0).le (𝔖.D.spacingAt_pos x).le) (div_le_div_of_nonneg_left (S.spacing_pos 0).le (D.spacingAt_pos x) (hle hx)) 2) (by positivity))
  -- the move along the segment
  have hseg := h.segment (X := X₁) (A := movedForm (S.spacing 0) y₁ I₁.form) (A' := movedForm (S.spacing 0) y I.form) (τ := 1 / (1024 * (S.L : ℝ) ^ 2 * Real.sqrt N)) (θ := (S.L : ℝ) ^ 2 * t₀) (t₁ := t₁) hGc hU hRM' hXT
    (hV₂.trans (EqOnBondsIn.gauge (fun b hb ↦ (hprod hbase₁ (bondsIn_mono hTX hb) (hT b hb).1 (hT b hb).2).symm) fun _ _ ↦ rfl)) hu hM hAd (hAc hbase₁ hfl₁.form_mem fun x hx ↦ hflow₁ hx) (hAc hbase hfl.form_mem fun x hx ↦ hflow hx)
    (fun x hx ↦ hA hbase₁ hx (hflow₁ hx)) (fun x hx ↦ hA hbase hx (hflow hx)) hP hn₁ hn₂ hn₃ ht hn₄ hr
  -- the excess of the move along the segment
  have hres := hseg.isExcessOn_of_isCollarFlow (X := X) (u := 1) (M := 1) (𝔄 := 𝔄) (σ := σ) (s := fun x ↦ 12302 * N * (S.L : ℝ) ^ 2 * M * s x) hfl hbase hGc hRM ht₀ hV hrate hCfl hCβ hβ hβd hβ₁ hXX₁ (fun x hx ↦ hX x (hXs hx)) (fun x hx ↦ hD x (hXs hx))
    (fun b hb ↦ ?_) (fun _ _ ↦ one_mem _) zero_le_one (fun x _ Z ↦ by rw [Pi.one_apply, inv_one, Ad_one, one_mul]) h𝔄c h𝔄 (fun x hx ↦ hσ x (hXs hx)) (fun x hx ↦ ?_) (fun x hx ↦ hq (hXs hx)) hτ₀' (fun x hx ↦ (one_mul _).trans_le (hKt (hXs hx)))
    (fun x hx ↦ (hKt (hXs hx)).trans (by norm_num)) (fun x hx ↦ mul_le_mul_of_nonneg_left (hts x hx) hKp.le) fun b hb μ hμ ↦ mul_le_mul_of_nonneg_left (hts' b hb μ hμ) hKp.le
  · exact hres.1.mono fun x _ ↦ by
      linarith only []
  · have hx := (mem_bondsIn.1 hb).1
    rw [hprod hbase (bondsIn_mono hXX hb) (small ((hflow hx).trans (hq hx)) b.1) (small ((hbase.unitNorm_le _ (hXY hx)).trans hτ₀') b.1)]
    simp [Config.gauge]
  · have h₁ : 0 ≤ (S.L : ℝ) ^ 2 * Real.sqrt N * (t₀ + τ₀ + (Cfl + Cβ β) * σ x) := mul_nonneg (by positivity) (add_nonneg (add_nonneg ht₀ hτ₀) (hq₀ (hXs hx)))
    linarith only [h₁, hσs x (hXs hx)]

end CoreLean.WilsonLoop
