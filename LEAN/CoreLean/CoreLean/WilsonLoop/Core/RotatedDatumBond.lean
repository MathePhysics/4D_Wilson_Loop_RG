module

public import CoreLean.WilsonLoop.Core.FlowStep
public import CoreLean.WilsonLoop.Core.RotatedDatum
public import CoreLean.WilsonLoop.Core.RotatedForm

/-!
# The rotated datum of a step at a bond of a layer

The bounds of `exists_rotated_datum_le` at a retained bond of the sequence, from the bounds of the forms near the
bond in the spacing of the sequence.  The conjugation by an average `Mⁿ(e^{ia₀A}U)(c)` has the norm `1 + Cτ`, since
this average is `e^{iD}V` with `V` in `G` and `‖D‖ ≤ Cτ`.

## Main statements

* `CoreLean.WilsonLoop.exists_norm_Ad_averaged_le`
* `CoreLean.WilsonLoop.exists_rotated_datum_at_bond_le`

## References

* Core `lem:collar-flow`, `eq:gauge-oscillation`, `eq:flow-remainder`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports WalkLocal SFBounds SequenceOperators Lattices SequenceIndex SequenceAverages
  MultiscaleAverages PairConcrete BlockFormDirichlet BlockFormDirichlet.LayerBump RetainedGauge
  RetainedVariational RetainedUnit RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The conjugation by an average of a moved configuration** (Core, `prop:relative-average-order`): its norm
and that of its inverse are at most `1 + Cτ`, if `Lⁿ‖A‖ ≤ τ` on the two blocks of the bond. -/
theorem exists_norm_Ad_averaged_le (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ S : SeqDom, hS S = h → ∀ n : ℕ, n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U → ∀ (A : Form1 N (SequenceAverages.N0 S)) (α τ : ℝ), 0 ≤ α → α ≤ c → 0 ≤ τ → τ ≤ c →
      (∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
        hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (((S.L : ℝ) ^ 2)⁻¹) ^ n) →
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (S.L : ℝ) ^ n * ‖A μ x‖ ≤ τ) →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q → blockN S n (y + unit _ μ) ⊆ Q →
      ∀ X : Matrix (Fin N) (Fin N) ℂ,
        ‖Ad (averaged S (AverageHolo.moveC U A) n μ y) X‖ ≤ (1 + C * τ) * ‖X‖ ∧
        ‖Ad (averaged S (AverageHolo.moveC U A) n μ y)⁻¹ X‖ ≤ (1 + C * τ) * ‖X‖ := by
  obtain ⟨δ, C₂, hδ, hC₂, hOrd⟩ := exists_pair_levels (N := N) G hGc h hh
  refine ⟨min δ (1 / (16 * (8 * C₂ + 20))), 32 * (8 * C₂ + 20), by positivity, by positivity, ?_⟩
  intro S hSh n hn Q U hU A α τ hα hαc hτ hτc hP hA μ y hy hy' X
  have hτ₁ : (8 * C₂ + 20) * τ ≤ 1 / 16 := by
    have h₁ := hτc.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith only [h₁]
  have hO := hOrd S hSh n hn Q U hU A 0 α τ 0 hα (hαc.trans (min_le_left _ _)) hτ (hτc.trans (min_le_left _ _)) le_rfl
    hδ.le hP hA (fun _ _ _ _ ↦ by simp) μ y hy hy'
  have hrb := rb_top (hS S) n μ
  obtain ⟨hD, hDn, -, -⟩ := hO.2.2.1 n le_rfl μ 0 hrb
  simp only [img_zero', baseOf_top, Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hD hDn
  have hC₂τ : 0 ≤ C₂ * τ := mul_nonneg hC₂ hτ
  have hV := SFBounds.VBchain_mem (hS S) S.mT S.k G hGc U hU n μ y
  obtain ⟨V, hVe⟩ : ∃ V : (Matrix (Fin N) (Fin N) ℂ)ˣ, V = SFBounds.VBchain (hS S) S.mT S.k G U n μ y := ⟨_, rfl⟩
  obtain ⟨D, hDe⟩ : ∃ D : Matrix (Fin N) (Fin N) ℂ,
      averaged S (AverageHolo.moveC U A) n μ y = expU (Complex.I • D) * V ∧ ‖D‖ ≤ (8 * C₂ + 20) * τ := by
    rw [hVe]
    exact ⟨_, hD, hDn.trans (by linarith only [hC₂τ, hτ])⟩
  rw [← hVe] at hV
  obtain ⟨hM, hDs⟩ := hDe
  have key (Z D' : Matrix (Fin N) (Fin N) ℂ) (hD' : ‖D'‖ ≤ (8 * C₂ + 20) * τ) :
      ‖Ad (expU (Complex.I • D')) Z‖ ≤ (1 + 32 * (8 * C₂ + 20) * τ) * ‖Z‖ := by
    have h₁ := norm_Ad_expU_sub_self_le (X := D') Z (hD'.trans hτ₁)
    have h₂ := norm_add_le (Ad (expU (Complex.I • D')) Z - Z) Z
    rw [sub_add_cancel] at h₂
    have h₃ := mul_le_mul_of_nonneg_left hD' (by positivity : 0 ≤ 32 * ‖Z‖)
    linarith only [h₁, h₂, h₃]
  rw [hM]
  refine ⟨?_, ?_⟩
  · rw [Ad_mul]
    refine (key _ D hDs).trans_eq ?_
    rw [SmallPlaquettes.norm_Ad_unitary G hV]
  · rw [mul_inv_rev, Ad_mul, SmallPlaquettes.norm_Ad_unitary G (G.carrier.inv_mem hV), CoreLean.expU_inv, ← smul_neg]
    exact key X (-D) (by rw [norm_neg]; exact hDs)

/-- **The rotated datum at a retained bond** (Core, `lem:collar-flow`, `eq:gauge-oscillation`, `eq:flow-remainder`):
`exists_rotated_datum_le` with the bounds of the forms near the bond in the spacing of the sequence. -/
theorem exists_rotated_datum_at_bond_le (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ T : SeqDom, hS T = h → 2 ≤ T.mT → 4 * T.L ≤ T.R * T.L ^ T.mM →
      ∀ Ω : Set (Tor (ellT T.L T.mT)), T.IsWide Ω →
      ∀ Z : Set (Site (SequenceAverages.N0 T)), T.ef ⁻¹' Ω ⊆ Z →
      ∀ U : Config N (SequenceAverages.N0 T), LatticeKappa.IsGField G U →
      ∀ t : ℝ, 0 ≤ t → (T.L : ℝ) ^ 2 * t ≤ c₀ → RetainedBaseFieldBounds (S := T) hG Z U t →
      ∀ c ∈ retainedLayerBonds T Ω, ∀ {A₁ A₂ A : Form1 N (SequenceAverages.N0 T)}
        {f : Form0 N (SequenceAverages.N0 T)} {τ u w φ r : ℝ},
      0 ≤ τ → τ ≤ c₀ → 0 ≤ u → u ≤ c₀ → 0 ≤ w → w ≤ c₀ → φ ≤ c₀ → 0 ≤ r →
      (∀ z, T.ef z ∈ Ω → dist (T.ef z) c.val.2.1 ≤ 2 * sp T.L T.k c.scale → ∀ ρ, T.ef (z + unit _ ρ) ∈ Ω →
        T.L * (vectorBlockSpacing T z * ‖A₁ ρ z‖) ≤ τ ∧ T.L * (vectorBlockSpacing T z * ‖A₂ ρ z‖) ≤ τ ∧
        T.L * (vectorBlockSpacing T z * ‖A₁ ρ z - A₂ ρ z‖) ≤ u ∧ T.L * (vectorBlockSpacing T z * ‖A ρ z‖) ≤ r ∧
        T.L * (vectorBlockSpacing T z * ‖Ad (U ρ z) (f (z + unit _ ρ)) - f z‖) ≤ a0 T * w) →
      (∀ z, ‖f z‖ ≤ φ) →
      ∀ {θ : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
        {E : LBond T → Matrix (Fin N) (Fin N) ℂ} {s : ℂ} {ℓ ε : ℝ}, ℓ ≤ 1 / 8 → 0 ≤ ε → ε ≤ c₀ → ‖s‖ ≤ 1 →
      ‖(θ (bondStart c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ℓ →
      ‖(θ (bondEnd c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ℓ → ‖E c‖ ≤ ε →
      layerData T (AverageHolo.moveC U (aC T • A₁)) c = θ (bondStart c) *
        (expU (s • Complex.I • E c) * layerData T (AverageHolo.moveC U (aC T • A₂)) c) * (θ (bondEnd c))⁻¹ →
      ∀ {ϖ : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ y, ϖ y = θ y * (expU (Complex.I • f y))⁻¹) →
      ‖(ϖ (bondEnd c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          (1 + C * τ) * ‖(ϖ (bondStart c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ + C * (ε + (u + w + τ * φ)) ∧
      ‖(ϖ (bondStart c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          (1 + C * τ) * ‖(ϖ (bondEnd c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ + C * (ε + (u + w + τ * φ)) ∧
      ‖flowRemainder T (AverageHolo.moveC U (aC T • A₂)) (AverageHolo.moveC U (aC T • A₁)) θ A
          (AdF1 (fun x ↦ expU (Complex.I • f x)) A) E s c‖ ≤
        C * (ℓ * ε + (ε + ‖(ϖ (bondStart c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ + (u + w + τ * φ)) * r) ∧
      ∀ X, ‖Ad (layerData T (AverageHolo.moveC U (aC T • A₁)) c) X‖ ≤ 2 * ‖X‖ := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hrot⟩ := exists_rotated_datum_le (N := N) G hGc h hh
  obtain ⟨c₂, C₂, hc₂, hC₂, had⟩ := exists_norm_Ad_averaged_le (N := N) G hGc h hh
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = min (min c₁ c₂) (1 / C₂) := ⟨_, rfl⟩
  have hc₀p : 0 < c₀ := by rw [hc₀]; positivity
  have hc₀₁ : c₀ ≤ c₁ := hc₀ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc₀₂ : c₀ ≤ c₂ := hc₀ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hc₀₃ : C₂ * c₀ ≤ 1 := by
    have h₁ : c₀ ≤ 1 / C₂ := hc₀ ▸ min_le_right _ _
    rwa [le_div_iff₀' hC₂] at h₁
  refine ⟨c₀, C₁ + C₂, hc₀p, by positivity, ?_⟩
  intro T hTh hmT hRM Ω hΩ Z hΩZ U hU t ht htc hUb c hc A₁ A₂ A f τ u w φ r hτ hτc hu huc hw hwc hφc hr hA hf θ E s ℓ ε
    hℓ hε hεc hs₁ hθ hθ' hE hdata ϖ hϖ
  have hL₃ := T.three_le_L
  have hL : (1 : ℝ) < T.L := by exact_mod_cast (by omega : 1 < T.L)
  have hck : c.scale ≤ T.k := c.property.1
  have ha₀ := a0_pos T
  have hsp : sp T.L T.k c.scale = (T.L : ℝ) ^ c.scale * a0 T := rfl
  have hmul {z : Site (SequenceAverages.N0 T)} (hz : dist (T.ef z) c.val.2.1 ≤ 2 * sp T.L T.k c.scale)
      (X : Matrix (Fin N) (Fin N) ℂ) :
      sp T.L T.k c.scale * ‖X‖ ≤ T.L * (vectorBlockSpacing T z * ‖X‖) := by
    have h₁ := mul_le_mul_of_nonneg_right (LBond.ac_le_mul_spacing (c := c) (z := z) hRM hz) (norm_nonneg X)
    exact h₁.trans_eq (by ring)
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (Site (SequenceAverages.N0 T)),
      Q = {z | T.ef z ∈ Ω ∧ dist (T.ef z) c.val.2.1 ≤ 2 * sp T.L T.k c.scale} := ⟨_, rfl⟩
  have hQm {z : Site (SequenceAverages.N0 T)} (hz : z ∈ Q) :
      T.ef z ∈ Ω ∧ dist (T.ef z) c.val.2.1 ≤ 2 * sp T.L T.k c.scale := by rw [hQ] at hz; exact hz
  -- the plaquettes
  have hplaq : ∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
      hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ c₀ * (((T.L : ℝ) ^ 2)⁻¹) ^ c.scale := by
    intro μ ν x h₁ h₂ h₃ h₄
    obtain ⟨i, hi⟩ : ∃ i, i = c.scale - 1 := ⟨_, rfl⟩
    have hmem {z : Site (SequenceAverages.N0 T)} (hz : z ∈ Q) : z ∈ T.ef ⁻¹' T.Ω i ∩ T.ef ⁻¹' Ω := by
      refine ⟨T.mem_toDomSeq_Ω.1 ((T.toDomSeq.mem_iff z i).2 ?_), (hQm hz).1⟩
      have j₁ := LBond.ac_le_mul_spacing (c := c) (z := z) hRM (hQm hz).2
      have j₂ : (T.L : ℝ) ^ c.scale ≤ (T.L : ℝ) ^ (T.toDomSeq.sc z + 1) := by
        refine le_of_mul_le_mul_right ?_ (a0_pos T)
        have j₃ : c.ac = (T.L : ℝ) ^ c.scale * a0 T := rfl
        rw [← j₃]
        exact j₁.trans_eq (by unfold vectorBlockSpacing; ring)
      have j₄ := (pow_le_pow_iff_right₀ hL).1 j₂
      omega
    have h₅ := hs_plaq_sub_one_le_of_baseFieldBounds (W := T.ef ⁻¹' Ω) hΩZ hUb (i := i) (by omega)
      (μ := μ) (ν := ν) (x := x) ⟨hmem h₁, hmem h₂, hmem h₃, hmem h₄⟩
    refine h₅.trans ?_
    have h₆ : (a0 T / sp T.L T.k i) ^ 2 = (((T.L : ℝ) ^ 2)⁻¹) ^ i := by
      have j₁ : sp T.L T.k i = (T.L : ℝ) ^ i * a0 T := rfl
      have j₂ := (a0_pos T).ne'
      have j₃ : a0 T / ((T.L : ℝ) ^ i * a0 T) = ((T.L : ℝ) ^ i)⁻¹ := by field_simp
      rw [j₁, j₃, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm i 2]
    have h₇ : (((T.L : ℝ) ^ 2)⁻¹) ^ i ≤ (T.L : ℝ) ^ 2 * (((T.L : ℝ) ^ 2)⁻¹) ^ c.scale := by
      have j₁ : (((T.L : ℝ) ^ 2)⁻¹) ^ (i + 1) ≤ (((T.L : ℝ) ^ 2)⁻¹) ^ c.scale :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL.le)) (by omega)
      have j₂ := mul_le_mul_of_nonneg_left j₁ (by positivity : 0 ≤ (T.L : ℝ) ^ 2)
      refine le_trans (le_of_eq ?_) j₂
      have j₃ : (T.L : ℝ) ^ 2 * ((T.L : ℝ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      rw [pow_succ (((T.L : ℝ) ^ 2)⁻¹) i, mul_left_comm, j₃, mul_one]
    rw [h₆]
    have h₈ := mul_le_mul_of_nonneg_left h₇ ht
    have h₉ : 0 ≤ (((T.L : ℝ) ^ 2)⁻¹) ^ c.scale := by positivity
    have h₁₀ := mul_le_mul_of_nonneg_right htc h₉
    linarith only [h₈, h₁₀]
  have hpow : 0 ≤ (((T.L : ℝ) ^ 2)⁻¹) ^ c.scale := by positivity
  have hb₁ : blockN T c.scale (crd T c.scale c.val.2.1) ⊆ Q := fun z hz ↦ by
    rw [hQ]; exact LBond.mem_of_mem_blockN hΩ hRM hc (Or.inl hz)
  have hb₂ : blockN T c.scale (crd T c.scale c.val.2.1 + unit _ c.val.2.2) ⊆ Q := fun z hz ↦ by
    rw [hQ]; exact LBond.mem_of_mem_blockN hΩ hRM hc (Or.inr hz)
  have hA' (ρ : Fin 4) (z : Site (SequenceAverages.N0 T)) (hz : z ∈ Q) (hz' : z + unit _ ρ ∈ Q) :=
    hA z (hQm hz).1 (hQm hz).2 ρ (hQm hz').1
  -- the conjugation by the average
  have had' := had T hTh c.scale hck Q U hU (aC T • A₁) c₀ τ hc₀p.le hc₀₂ hτ (hτc.trans hc₀₂) hplaq
    (fun ρ z hz hz' ↦ by
      have h₁ := (hmul (hQm hz).2 (A₁ ρ z)).trans (hA' ρ z hz hz').1
      rw [Pi.smul_apply, Pi.smul_apply, norm_aC_smul, ← mul_assoc, ← hsp]
      exact h₁) c.val.2.2 (crd T c.scale c.val.2.1) hb₁ hb₂
  have hq₂ : 1 + C₂ * τ ≤ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hτc hC₂.le
    linarith only [h₁, hc₀₃]
  obtain ⟨m₁, m₂, m₃⟩ := hrot T hTh hmT Q U hU c
    (fun μ ν x h₁ h₂ h₃ h₄ ↦ (hplaq μ ν x h₁ h₂ h₃ h₄).trans (mul_le_mul_of_nonneg_right hc₀₁ hpow)) hb₁ hb₂
    (A₁ := A₁) (A₂ := A₂) (A := A) (f := f) (τ := τ) (u := u) (w := w) (φ := φ) (t := r) hτ (hτc.trans hc₀₁) hu
    (huc.trans hc₀₁) hw (hwc.trans hc₀₁) (hφc.trans hc₀₁) hr
    (fun ρ z hz hz' ↦ (hmul (hQm hz).2 _).trans ((hA' ρ z hz hz').1.trans (hτc.trans hc₀₁)))
    (fun ρ z hz hz' ↦ (hmul (hQm hz).2 _).trans (hA' ρ z hz hz').2.1)
    (fun ρ z hz hz' ↦ (hmul (hQm hz).2 _).trans (hA' ρ z hz hz').2.2.1)
    (fun ρ z hz hz' ↦ (hmul (hQm hz).2 _).trans (hA' ρ z hz hz').2.2.2.1) hf
    (fun ρ z hz hz' ↦ by
      have h₁ := (hmul (hQm hz).2 (Ad (U ρ z) (f (z + unit _ ρ)) - f z)).trans (hA' ρ z hz hz').2.2.2.2
      refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h₁) ha₀
      rw [hsp]; ring)
    (θ := θ) (E := E) (s := s) (ℓ := ℓ) (ε := ε) (q := 1 + C₂ * τ) hℓ hε (hεc.trans hc₀₁) hs₁
    (by have := mul_nonneg hC₂.le hτ; linarith only [this]) hq₂ hθ hθ' hE had' hdata (ϖ := ϖ) hϖ
  have hσ : 0 ≤ ε + (u + w + τ * φ) := by
    have hφ : 0 ≤ φ := (norm_nonneg _).trans (hf (bondStart c))
    positivity
  have hq₃ : 1 + C₂ * τ ≤ 1 + (C₁ + C₂) * τ := by
    have := mul_nonneg hC₁.le hτ; linarith only [this]
  have hC₃ : C₁ ≤ C₁ + C₂ := by linarith only [hC₂]
  refine ⟨m₁.trans (add_le_add (mul_le_mul_of_nonneg_right hq₃ (norm_nonneg _)) (mul_le_mul_of_nonneg_right hC₃ hσ)),
    m₂.trans (add_le_add (mul_le_mul_of_nonneg_right hq₃ (norm_nonneg _)) (mul_le_mul_of_nonneg_right hC₃ hσ)),
    m₃.trans (mul_le_mul_of_nonneg_right hC₃ ?_),
    fun X ↦ (had' X).1.trans (mul_le_mul_of_nonneg_right hq₂ (norm_nonneg X))⟩
  have hℓ₀ : 0 ≤ ℓ := (norm_nonneg _).trans hθ
  have h₁ : 0 ≤ ε + ‖(ϖ (bondStart c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ + (u + w + τ * φ) := by
    have := norm_nonneg ((ϖ (bondStart c) : Matrix (Fin N) (Fin N) ℂ) - 1)
    linarith only [this, hσ]
  positivity

end CoreLean.WilsonLoop

end

end
