module

public import CoreLean.WilsonLoop.Core.ArgumentGaugeBlock
public import CoreLean.WilsonLoop.Core.AnchorReactionBound
public import CoreLean.WilsonLoop.Core.PlainChainFar
public import CoreLean.WilsonLoop.Core.PlainChainKept
public import CoreLean.RelativeAverageOrder
public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge
public import CoreLean.WilsonLoop.Core.CurrentLocality

/-!
# The rotation and boundary field on the comparison disc

Core, `lem:kept-pieces`, `eq:read-boundary-field` and `eq:kept-rotation`.
All logarithms are written in the plain frame. The inputs at zero are fixed
when the parameters of the chain change.
-/

@[expose] public section

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ρ : StepRadii}

/-- The data of `eq:kept-rotation` in the plain frame, with
`exp (i L) = k⁻¹ ω k` and `exp (i B) = k⁻¹ Q k` at the first end of a bond. -/
structure KeptChange (N l m : ℕ) where
  L : Site l → Matrix (Fin N) (Fin N) ℂ
  B : Fin m → Form1 N l
  /-- The plain rotation `k⁻¹ u`. -/
  r : Site l → (Matrix (Fin N) (Fin N) ℂ)ˣ
  /-- The rotation of the piece. -/
  g : Site l → (Matrix (Fin N) (Fin N) ℂ)ˣ
  /-- The boundary field of the argument. -/
  h : Fin m → Form1 N l

namespace KeptChange

variable {l m : ℕ} [NeZero l] (d : KeptChange N l m)

/-- The change of representative relative to the plain frame. -/
def turn (z : ℂ) (x : Site l) := expU (Complex.I • (-(z • d.L x)))

/-- The rotation of the term on the disc. -/
def rotation (z : ℂ) (x : Site l) := d.turn z x * d.r x * d.g x

/-- The logarithm of the product in `eq:read-boundary-field`, rotated back. -/
def field (z : ℂ) (i : Fin m) : Form1 N l :=
  fun μ x ↦ Ad (d.turn z x) (psi (z • d.B i μ x) (Ad (d.r x) (d.h i μ x)))

/-- Bounds before interpolation. The numbers on a layer are expressed in
units of the radius of the old term. Unused boundary bonds may be filled by zero. -/
structure IsSmall (G : GaugeGroup N) (Z : ℝ) (rb : BoundaryRadii)
    (Ω : ℕ → Finset (Site l)) (Y : Finset (Site l)) (Sd : ℕ → Set (Fin 4 × Site l)) : Prop where
  valid : rb.IsValid m
  lie : ∀ x, d.L x ∈ G.lieC
  plain : ∀ x, d.r x ∈ G.complexified
  input : ∀ x, d.g x ∈ G.complexified
  chart : ∀ i μ x, Z * ‖d.B i μ x‖ ≤ 1 / 32 ∧ ‖Ad (d.r x) (d.h i μ x)‖ ≤ 1 / 32
  layer : ∀ x ∈ Y, ∀ i, 1 ≤ i → i ≤ m → (x ∈ Ω i ∨ i = 1) → x ∉ Ω (i + 1) →
    let t := rb.rotation i * 2⁻¹ ^ (m - i)
    Z * ‖d.L x‖ ≤ t / 96 ∧ AdBound (d.r x) (1 + t / 16) ∧ AdBound (d.g x) (1 + t / 2)
  bond : ∀ (i : Fin m) μ x, (μ, x) ∈ Sd (i + 1) →
    let t := (2⁻¹ : ℝ) ^ (m - (i + 1))
    d.B i μ x ∈ G.lieC ∧ d.h i μ x ∈ G.lieC ∧ Z * ‖d.L x‖ ≤ t / 192 ∧
      Z * ‖d.B i μ x‖ ≤ rb.field (i + 1) * t / 256 ∧
      AdBound (d.r x) (1 + t / 32) ∧ ‖d.h i μ x‖ ≤ rb.field (i + 1) * (1 + t / 2) / 2

/-- The bounds at age at least one from `lem:anchor-reaction` and `lem:chain-far`. -/
def AtAnchor (x : Site l) (Z θ : ℝ) : Prop :=
  0 ≤ θ ∧ θ ≤ 1 ∧ Z * ‖d.L x‖ ≤ θ / 64 ∧
    AnchorBound (d.r x) (θ / 32) ∧ AnchorBound (d.g x) (7 / 16 * θ)

variable {d} {Z : ℝ} {rb : BoundaryRadii} {Ω : ℕ → Finset (Site l)} {Y : Finset (Site l)}
  {Sd : ℕ → Set (Fin 4 × Site l)} {z : ℂ}

omit [NeZero N] [NeZero l] in
theorem turn_analytic (d : KeptChange N l m) (x : Site l) (z : ℂ) :
    AnalyticAt ℂ (fun w ↦ (d.turn w x : Matrix (Fin N) (Fin N) ℂ)) z :=
  analyticAt_expU (f := fun w : ℂ ↦ -(w • d.L x)) (analyticAt_id.smul analyticAt_const).neg _

omit [NeZero N] [NeZero l] in
theorem rotation_analytic (d : KeptChange N l m) (z : ℂ) (x : Site l) :
    AnalyticAt ℂ (fun w ↦ (d.rotation w x : Matrix (Fin N) (Fin N) ℂ)) z :=
  ((d.turn_analytic x z).mul analyticAt_const).mul analyticAt_const

omit [NeZero N] [NeZero l] in
theorem IsSmall.turn_mem (hG : G.LieInput) (h : d.IsSmall G Z rb Ω Y Sd) (z : ℂ) (x : Site l) :
    d.turn z x ∈ G.complexified :=
  expU_mem_complexified hG ((G.lieCSubmodule hG).neg_mem
    ((G.lieCSubmodule hG).smul_mem z (h.lie x)))

omit [NeZero N] [NeZero l] in
theorem IsSmall.rotation_mem (hG : G.LieInput) (h : d.IsSmall G Z rb Ω Y Sd) (z : ℂ) (x : Site l) :
    d.rotation z x ∈ G.complexified :=
  G.complexified.mul_mem (G.complexified.mul_mem (h.turn_mem hG z x) (h.plain x)) (h.input x)

omit [NeZero N] in
theorem IsSmall.field_analytic (h : d.IsSmall G Z rb Ω Y Sd) :
    AnalyticOnNhd ℂ d.field (ball 0 Z) := by
  intro z hz
  refine analyticAt_pi_iff.2 fun i ↦ analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
  have h₁ := (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le
    (norm_nonneg (d.B i μ x))).trans (h.chart i μ x).1
  have h₂ := (h.chart i μ x).2
  have ha := analyticAt_psi_comp (f := fun w : ℂ ↦ w • d.B i μ x)
    (g := fun _ ↦ Ad (d.r x) (d.h i μ x)) (e := z)
    (analyticAt_id.smul analyticAt_const) analyticAt_const (by
      rw [norm_smul]
      linarith only [h₁, h₂])
  exact ((d.turn_analytic x z).mul ha).mul (d.turn_analytic x z).val_units_inv

omit [NeZero N] [NeZero l] in
theorem turn_bound (hz : z ∈ ball (0 : ℂ) Z) {x : Site l} {t : ℝ}
    (hs : Z * ‖d.L x‖ ≤ t) (ht : t ≤ 1) : AnchorBound (d.turn z x) (2 * t) := by
  have h : ‖z • d.L x‖ ≤ t := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg _)).trans hs
  have hn : ‖-(z • d.L x)‖ ≤ t := by rwa [norm_neg]
  constructor
  · exact (norm_expU_I_smul_sub_one_le_two_mul (hn.trans ht)).trans (by gcongr)
  · rw [turn, expU_inv, smul_neg, neg_neg]
    exact (norm_expU_I_smul_sub_one_le_two_mul (h.trans ht)).trans (by gcongr)

omit [NeZero l] in
theorem turn_ad (hz : z ∈ ball (0 : ℂ) Z) {x : Site l} {t : ℝ}
    (hs : Z * ‖d.L x‖ ≤ t) (ht : t ≤ 1 / 2) : AdBound (d.turn z x) (1 + 6 * t) := by
  have h := turn_bound hz hs (by linarith only [ht])
  have ht₀ := (norm_nonneg _).trans h.1
  exact h.adBound (by linarith only [mul_le_mul_of_nonneg_right ht ht₀])

omit [NeZero N] [NeZero l] in
/-- At an anchor the margin is measured at the scale of the relic term. -/
theorem AtAnchor.rotation_le {x : Site l} {θ : ℝ} (h : d.AtAnchor x Z θ)
    (hz : z ∈ ball (0 : ℂ) Z) {lam : ℝ} (hl : 7 / 8 ≤ lam) :
    AnchorBound (d.rotation z x) (lam * θ) := by
  obtain ⟨ht, ht₁, hL, hr, hg⟩ := h
  refine AnchorBound.mono ?_ (((turn_bound hz hL (by linarith only [ht₁])).mul hr).mul hg)
  linarith only [mul_le_mul_of_nonneg_right hl ht, mul_le_mul_of_nonneg_right ht₁ ht,
    mul_le_mul_of_nonneg_right ht₁ (sq_nonneg θ), ht]

omit [NeZero l] in
theorem IsSmall.isRotation (hG : G.LieInput) (h : d.IsSmall G Z rb Ω Y Sd)
    (hz : z ∈ ball (0 : ℂ) Z) : IsRotation G Ω rb m Y (d.rotation z) := by
  intro x hx
  refine ⟨h.rotation_mem hG z x, fun i hi him hΩ hΩ' ↦ ?_⟩
  obtain ⟨hL, hr, hg⟩ := h.layer x hx i hi him hΩ hΩ'
  let t := rb.rotation i * 2⁻¹ ^ (m - i)
  obtain ⟨h₀, h₁⟩ := h.valid.rotation_mem i hi him
  have ht : 0 ≤ t := by unfold t; positivity
  have ht₁ : t ≤ 1 := (mul_le_of_le_one_right h₀.le (pow_le_one₀ (by norm_num) (by norm_num))).trans h₁
  have hl : 7 / 8 ≤ rb.margin := by rcases h.valid.margin_eq with e | e <;> norm_num [e]
  have hturn := turn_ad hz hL (by change t / 96 ≤ _; linarith only [ht₁])
  rw [mul_assoc rb.margin]
  change AdBound (_ * _ * _) (1 + rb.margin * t)
  refine AdBound.mono ?_ (AdBound.mul (by positivity) (by positivity)
    (AdBound.mul (by positivity) (by positivity) hturn hr) hg)
  change (1 + 6 * (t / 96)) * (1 + t / 16) * (1 + t / 2) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hl ht, mul_le_mul_of_nonneg_right ht₁ ht,
    mul_le_mul_of_nonneg_right ht₁ (sq_nonneg t), ht]

omit [NeZero l] in
/-- The shifted boundary field stays inside its open radius. -/
theorem IsSmall.isBoundaryField (hG : G.LieInput) (h : d.IsSmall G Z rb Ω Y Sd)
    (hz : z ∈ ball (0 : ℂ) Z) : IsBoundaryField G rb m Sd (d.field z) := by
  intro i μ x hx
  let a := rb.field (i + 1)
  let t := (2⁻¹ : ℝ) ^ (m - (i + 1))
  have ha : 0 < a := (h.valid.field_mem (i + 1) (Nat.le_add_left _ _) i.2).1
  have ht : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hl : 7 / 8 ≤ rb.margin := by rcases h.valid.margin_eq with e | e <;> norm_num [e]
  obtain ⟨hB, hh, hL, hq, hr, hh'⟩ := h.bond i μ x hx
  have hX : ‖z • d.B i μ x‖ ≤ Z * ‖d.B i μ x‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg _)
  have h₁ := hX.trans (h.chart i μ x).1
  have h₂ := (h.chart i μ x).2
  refine ⟨GaugeGroup.Ad_mem_lieC hG (h.turn_mem hG z x) (psi_mem hG
    ((G.lieCSubmodule hG).smul_mem _ hB) (GaugeGroup.Ad_mem_lieC hG (h.plain x) hh)
    (by linarith only [h₁, h₂])), ?_⟩
  have hturn := turn_ad hz hL (by change t / 192 ≤ _; linarith only [ht₁])
  have hψ := (RelativeAverage.expU_mul_psi h₁ h₂).2
  have h₃ := (hr (d.h i μ x)).1.trans (mul_le_mul_of_nonneg_left hh' (by positivity))
  have h₄ : ‖psi (z • d.B i μ x) (Ad (d.r x) (d.h i μ x))‖ ≤ a * (1 + 3 / 4 * t) / 2 := by
    have h₅ := mul_le_mul_of_nonneg_right ht₁ (mul_pos ha ht).le
    change ‖_‖ ≤ (1 + t / 32) * (a * (1 + t / 2) / 2) at h₃
    have h₆ : ‖z • d.B i μ x‖ ≤ a * t / 256 := hX.trans hq
    linarith only [hψ, h₃, h₅, h₆, mul_pos ha ht, mul_le_mul_of_nonneg_left h₂
      (norm_nonneg (z • d.B i μ x))]
  refine ((hturn _).1.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))).trans_lt ?_
  change (1 + 6 * (t / 192)) * (a * (1 + 3 / 4 * t) / 2) < a * (1 + rb.margin * t) / 2
  linarith only [mul_le_mul_of_nonneg_right hl (mul_pos ha ht).le,
    mul_le_mul_of_nonneg_right ht₁ (mul_pos ha ht).le, mul_pos ha ht]

omit [NeZero N] [NeZero l] in
/-- The plain endpoint is independent of the two logarithms. -/
theorem IsSmall.zero (h : d.IsSmall G Z rb Ω Y Sd) :
    d.rotation 0 = d.r * d.g ∧ d.field 0 = fun i μ x ↦ Ad (d.r x) (d.h i μ x) := by
  constructor
  · funext x
    simp [rotation, turn]
  · funext i μ x
    have h₁ := (h.chart i μ x).2
    simp only [field, turn, zero_smul, neg_zero, smul_zero, expU_zero, Ad_one,
      psi_zero_left (lt_of_le_of_lt h₁ (by norm_num))]

omit [NeZero N] [NeZero l] in
/-- At one the rotation and boundary exponential are exactly
`eq:kept-rotation` and `eq:read-boundary-field`. -/
theorem IsSmall.one (h : d.IsSmall G Z rb Ω Y Sd) (hZ : 1 ≤ Z)
    (i : Fin m) (μ : Fin 4) (x : Site l)
    {k u ω Q : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hr : d.r x = k⁻¹ * u)
    (hL : expU (Complex.I • d.L x) = k⁻¹ * ω * k)
    (hB : expU (Complex.I • d.B i μ x) = k⁻¹ * Q * k) :
    d.rotation 1 x = (ω * k)⁻¹ * u * d.g x ∧
    expU (Complex.I • d.field 1 i μ x) =
      (ω * k)⁻¹ * (Q * expU (Complex.I • Ad u (d.h i μ x))) * (ω * k) := by
  have ht : d.turn 1 x = k⁻¹ * ω⁻¹ * k := by
    rw [turn, one_smul, smul_neg, ← expU_inv, hL]
    group
  have hb := (le_mul_of_one_le_left (norm_nonneg _) hZ).trans (h.chart i μ x).1
  constructor
  · rw [rotation, ht, hr]
    group
  · rw [field, ht, one_smul, ← Ad_smul, ← expU_conj,
      ← (RelativeAverage.expU_mul_psi hb (h.chart i μ x).2).1, hB, hr,
      ← Ad_smul, ← expU_conj, ← Ad_smul, ← expU_conj]
    group

end KeptChange

omit [NeZero N] in
/-- At zero the pair is the plain frame with its current. -/
theorem keptPair_zero {S : SeqDom} (X : Set (Tor (ellT S.L S.mT)))
    (Y : Finset (Site (SequenceAverages.N0 S))) (W : Config N (SequenceAverages.N0 S))
    (H : Form1 N (SequenceAverages.N0 S)) :
    keptPair S hG X Y W H 0 = PairOn.ofCurrent (aC S) hG Y W := by
  unfold keptPair
  congr 1
  funext μ x
  simp [expMul, cutForm]

omit [NeZero N] in
/-- At one the representative is the transform of the third configuration by
`(ω k)⁻¹`. The cut of the move at the boundary of the reading set is invisible
to the interior current, which is the part read by the term. -/
theorem DomainSeq.IsSmoothLayerMove.keptPair_one {S : Scales}
    {e e₀ R R₀ : ℕ} {he : e ≤ S.mT} {he₀ : e₀ ≤ S.mT} [NeZero R₀]
    {D : DomainSeq S e he R} (D₀ : DomainSeq S e₀ he₀ R₀) (hG : G.LieInput)
    {X Y : Finset (Site S.size)} (hX : X ⊆ Y)
    {V W U : Config N S.size} {H : Form1 N S.size}
    {k w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {t : Site S.size → ℝ}
    (h : D.IsSmoothLayerMove G Y V t H w U) (hv : EqOnBondsIn Y V (W.gauge k))
    {M : ℝ} (hM : 0 ≤ M) (hk : ∀ x ∈ Y, ∀ A, ‖Ad (k x)⁻¹ A‖ ≤ M * ‖A‖) :
    let T := X.image (Site.cast D₀.size_eq_N0)
    let F := Form1.cast D₀.size_eq_N0 (AdF1 (fun x ↦ (k x)⁻¹) H)
    (keptPair D₀.toSeqDom hG (S.toTorus X) T (W.cast D₀.size_eq_N0) F 1).EqInner
      (PairOn.ofCurrent (aC D₀.toSeqDom) hG T ((U.gauge (w * k)⁻¹).cast D₀.size_eq_N0)) := by
  intro T F
  have heq := (h.relative_to_plain hv hM hk).1.gauge
    (u := (w * k)⁻¹) (v := (w * k)⁻¹) (fun _ _ ↦ rfl)
  rw [Config.gauge_gauge_inv] at heq
  have hb : EqOnBondsIn T (expMul (aC D₀.toSeqDom)
      (cutForm (bondsSet D₀.toSeqDom (S.toTorus X)) ((1 : ℂ) • F)) (W.cast D₀.size_eq_N0))
      ((U.gauge (w * k)⁻¹).cast D₀.size_eq_N0) := by
    rintro ⟨μ, x⟩ hx
    obtain ⟨y, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    have hc := mem_bondsIn.mp hx
    have hf : (μ, y.cast D₀.size_eq_N0) ∈ bondsSet D₀.toSeqDom (S.toTorus X) := by
      change y.cast D₀.size_eq_N0 ∈ RetainedSmallField.fineSet D₀.toSeqDom (S.toTorus X) ∧
        y.cast D₀.size_eq_N0 + unit _ μ ∈ RetainedSmallField.fineSet D₀.toSeqDom (S.toTorus X)
      rw [show RetainedSmallField.fineSet D₀.toSeqDom (S.toTorus X) = _ from
        D₀.ef_preimage_toTorus X, ← Finset.coe_image]
      exact hc
    have hy : (μ, y) ∈ bondsIn X :=
      (cast_mem_bondsOf_fineSet_iff (D₀.ef_preimage_toTorus X)).mp hf
    dsimp only [F]
    rw [one_smul, expMul, cutForm, ite_eq_left hf, Form1.cast_apply_cast,
      Config.cast_apply_cast, Config.cast_apply_cast, aC, D₀.a0_toSeqDom]
    exact (heq _ (bondsIn_mono hX hy)).symm
  exact ⟨funext fun b ↦ hb _ b.2, fun b hbi ↦ current_congr_of_eqOnBondsIn _ hG hb hbi⟩

/-- The stronger anchor condition at the order of the density costs
`4⁻¹ ^ a` at age `a`. The extra half of the spatial exponential pays for it
even when the reading set meets the next layer (Core, `lem:kept-pieces`). -/
theorem kept_age_four {a : ℕ} (ha : 1 ≤ a) {β ρₙ ρₘ δ M d : ℝ}
    (hβ : (1 + β) ^ 2 ≤ 2) (hn : 0 ≤ ρₙ) (hm : 0 ≤ ρₘ)
    (hg : ρₙ ≤ (1 + β) * √a * ρₘ) (hδ : 0 ≤ δ) (hM : 4 ≤ 27 * δ * M)
    (hd : 27 * M * ((a : ℝ) - 2) ≤ d) (hd₀ : 0 ≤ d) :
    Real.exp (-(δ * d / 2)) * ρₙ ≤ 8 * Real.exp 2 * 4⁻¹ ^ a * ρₘ := by
  have h₁ : 2 * ((a : ℝ) - 2) ≤ δ * d / 2 := by
    rcases le_total (a : ℝ) 2 with he | he
    · linarith only [he, mul_nonneg hδ hd₀]
    · linarith only [mul_le_mul_of_nonneg_left hd hδ,
        mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr he)]
  have h₂ : Real.exp (-((a : ℝ) - 1)) ≤ 2 * 2⁻¹ ^ a := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [Nat.cast_succ, add_sub_cancel_right, Real.exp_neg, pow_succ, inv_pow,
      show 2 * ((2 ^ k : ℝ)⁻¹ * 2⁻¹) = (2 ^ k : ℝ)⁻¹ by ring]
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le k).trans_eq
        (by rw [← Real.exp_nat_mul, mul_one]))
  have he : Real.exp (-(δ * d / 2)) ≤ Real.exp 2 * Real.exp (-((a : ℝ) - 1)) *
      Real.exp (-((a : ℝ) - 1)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [h₁]
  refine (mul_le_mul_of_nonneg_right he hn).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)
    (anchorReaction_age ha hβ hm hg) (by positivity) (by positivity)).trans_eq ?_
  rw [show (4⁻¹ : ℝ) = 2⁻¹ * 2⁻¹ by norm_num, mul_pow]
  ring

/-- A choice of the move size in `keptDisc_of_plainComparison` at the radius
used by `BoundaryFamily.VariesBy.norm_keptPiece_le`. Here `θ` is the ratio
of the anchor move radius to `c ρₘ`. -/
theorem kept_move_radius {a : ℕ} (ha : 1 ≤ a) {β ρₙ ρₘ δ M d θ c A K : ℝ}
    (hβ : (1 + β) ^ 2 ≤ 2) (hn : 0 ≤ ρₙ) (hm : 0 < ρₘ)
    (hg : ρₙ ≤ (1 + β) * √a * ρₘ) (hδ : 0 ≤ δ) (hM : 4 ≤ 27 * δ * M)
    (hd : 27 * M * ((a : ℝ) - 2) ≤ d) (hd₀ : 0 ≤ d)
    (hc : 0 < c) (hθ : 0 < θ) (hA : 0 ≤ A) (hK : 0 < K)
    (hlarge : 128 * Real.exp 2 * A ≤ K * θ) :
    let ts := θ * (c * ρₘ) * 4⁻¹ ^ a / 4
    let Z := c * ρₙ * Real.exp (δ * d / 2) / K
    0 < ts ∧ 8 * (ts * (1 / 2)) ≤ θ * (c * ρₘ) * 4⁻¹ ^ a ∧
      Z * (A * Real.exp (-(δ * d))) ≤ ts / 2 * (1 / 2) := by
  intro ts Z
  refine ⟨by unfold ts; positivity, le_of_eq (by unfold ts; ring), ?_⟩
  have hage := kept_age_four ha hβ hn hm.le hg hδ hM hd hd₀
  have he : Real.exp (δ * d / 2) * Real.exp (-(δ * d)) = Real.exp (-(δ * d / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold Z ts
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  have h₁ := mul_le_mul_of_nonneg_left hage (mul_nonneg hc.le hA)
  have h₂ := mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ c * ρₘ * (4⁻¹ : ℝ) ^ a)
  rw [← he] at h₁
  linarith only [h₁, h₂]

namespace CoreTerm

variable [CompactSpace G.carrier] {C : CubeSystem} {n R R₀ : ℕ} [NeZero R] [NeZero R₀]
  {t : CoreTerm C G n} {c : DensityConstants C G} {Sp : DensitySpaces N C}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {hn : n ≤ D.toSeqDom.k}
  {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀}
  {Q : PairSetting hG D₀.toSeqDom} {𝓡₀ : Set (Root D₀.toSeqDom N)}
  {Da : ℕ} {θmv τ : ℕ → ℝ} {lam : ℝ}
  {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))}

/-- The disc with the interpolated rotation and boundary field of `lem:kept-pieces` for the old relic term on the support of its label.
The class is the one in `IsDensityTerm.oldTerm_variesBy`. -/
theorem keptDisc_of_plainComparison (r : {r // r ∈ t.label.relics}) (hm : r.1.1 < n)
    (hD : ∀ l ≤ n, D.Ω l = t.label.Ω l)
    (hdef : t.IsDefinedAt c D hn Q ρ 𝓡₀ Da θmv τ 𝔉 (.inr r) lam)
    (heval : t.ContainsEvalFamilies c Sp D hn Q ρ 𝓡₀)
    {F : ScaleForms N (SequenceAverages.N0 D.toSeqDom)} (hF : F ∈ 𝔉)
    (hFl : ∀ l μ x, F l μ x ∈ G.lie) (p : t.Pending)
    {P : PairData D₀.toSeqDom N} (hJ : P.J = current (aC D₀.toSeqDom) hG P.Ub)
    {Z ts b : ℝ} (hZ : 1 < Z) (ht : 0 < ts)
    (ha : 8 * (ts * (1 / 2)) ≤ θmv r.1.1 * 4⁻¹ ^ (n - r.1.1))
    (hb : Z * b ≤ ts / 2 * (1 / 2))
    {H : Form1 N (SequenceAverages.N0 D₀.toSeqDom)} (hH : ∀ μ x, H μ x ∈ G.lieC)
    (d : KeptChange N (SequenceAverages.N0 D.toSeqDom) r.1.1) :
    let Ωb := t.ownLayers D hn (.inr r)
    let o := t.oldTerm c D hn lam Ωb (.inr r)
    let X := C.toScales.toTorus (t.oldSupport D hn (.inr r) ∩ t.label.support)
    let Y := o.B.support o.X
    let rb : BoundaryRadii := ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩
    let V := fun z ↦ o.B o.X (keptPair D₀.toSeqDom hG X Y P.Ub H z) F p
      (d.rotation z) (d.field z)
    MovePair Q ρ 𝓡₀ P r.1.1 r.1.1 D.toSeqDom.Ω X X ts (1 / 2) →
    IsRegularIn hG D₀.toSeqDom τ r.1.1 D.toSeqDom.Ω (t.marginZone D hn (.inr r)) P.U →
    FieldBounds D₀.toSeqDom X r.1.1 P.U Q.βd b H →
    d.IsSmall G Z rb Ωb Y (o.geo.boundaryBondsIn o.Sd Y) →
    (∀ x ∈ C.relicAnchors r.1, x ∈ t.label.support →
      d.AtAnchor (x.cast D.size_eq_N0) Z (C.anchorConst * c.collection.ρ₂ r.1.1)) →
    o.B.KeptDisc o.X {φ | (φ.map (pullArgs D.size_eq_N0 fun x hx ↦
      (((t.relicTerm r.1 r.2).term.cut t.label.support).castGrid_support D.size_eq_N0
        (FinerIdx.grid (S := D.toSeqDom) hn (t.action.relicIdx t.label D hn r).1) rfl
        (TermAction.sameCubes_grid D hn (t.action.relicIdx t.label D hn r)) x).2 hx)).map
        (BdArgs.cut (X := (t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube})) ∈
          Sp.relicFamiliesIn r.1.1 t.label.support
            ((t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube})}
      F p Z (V 0) (V 1) := by
  intro Ωb o X Y rb V M hreg hB hs hanc
  refine keptDisc_of_plainMove (D₀ := D₀) (P := P) r hm hD hdef heval hF hFl p hJ hZ ht ha hb
    hH d.rotation d.field (fun z _ ↦ hs.rotation_mem hG z)
    (fun z _ ↦ d.rotation_analytic z) hs.field_analytic M hreg hB ?_
  intro z hz
  refine ⟨hs.isRotation hG hz, ?_, hs.isBoundaryField hG hz⟩
  intro q hq y hy hyW
  have e : q = r.1 := Finset.mem_singleton.mp hq
  subst q
  change AnchorBound _ (lam * (C.anchorConst * c.collection.ρ₂ r.1.1) * 2⁻¹ ^ (r.1.1 - r.1.1))
  rw [Nat.sub_self, pow_zero, mul_one]
  exact (hanc y hy hyW).rotation_le hz (by
    have hv : lam = 7 / 8 ∨ lam = 1 := hs.valid.margin_eq
    rcases hv with e | e <;> norm_num [e])

end CoreTerm

end CoreLean.WilsonLoop

end
