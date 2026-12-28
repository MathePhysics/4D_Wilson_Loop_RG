module

public import CoreLean.StepCov

@[expose] public section

/-! # The numbers of `thm:small-field-step` and the properties of its family

BALABAN_CORE.tex, `thm:small-field-step`: the numbers
`ᾱ₁ = ½min{γ^f(M), a₆, b/C₁₈}`, `ᾱ₀ = ᾱ₁/(5max{1, C₁₈}MB_r)`, `E₀ = max{1, 3C_det, 66d(M+1)⁴e^{15κ}}`.
* `stepα₁`, `stepα₀`, `stepE₀`, and `FluctStep.E₀new_eq`: the constant of the bound of the family is `E₀`.
* `step_numbers_linear`: "The numbers" of the proof, the size of `M''`: since `γ^f(M) ≥ c min{γ, 1}M^{-5}`, the condition
  `C₂₀e^{-½δ₆M} ≤ ᾱ₀` holds for every `M ≥ C(1 + log B_r + log⁺γ⁻¹)`; `step_numbers`: it holds for all large `M`.
* `gammaKappa`, `exists_log_gammaKappa_le`: the number `γ_κ`, with `log γ_κ⁻¹ ≤ C(1 + κ)`.
* `spaceRadii`: the radii `ᾱ₀`, `ᾱ₁` satisfy `eq:fluctuation-space-radii`.
* `StepTerms`: the properties (i)–(vi) of `def:regular-terms` and the locality (vii) of a family (`StepTerms.toRegularTerms`).
* `isInner_univ`, `bStarΛ_univ`: the region `Λ = 𝕋` of the torus setting. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The properties (i)–(vii) of `def:regular-terms`** of a family `E` at scale `j`. -/
structure StepTerms {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (j : ℕ) (α₀ α₁ E₀ κ : ℝ) (E : TermFamily (N := N) S) :
    Prop where
  holo : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, HolomorphicOnPairs S G (fun q => E X q z) (pairSpace₂ Q j X α₀ α₁)
  gauge_inv : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
    ∀ w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) → E X (gaugePair S w q) z = E X q z
  bound : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
    ‖E X q z‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)
  sum_covariant : ∀ hj : j ≤ S.k, ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry S j)
    (B : LBond (fullSeq S j hj) → Matrix (Fin N) (Fin N) ℂ), (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) →
    ∀ U : Config N (SequenceAverages.N0 S), MinimalField (fullSeq S j hj) hG Q.P.aV0 (fun c => expU (Complex.I • B c)) U →
      (∀ X, IsLocDomain S j X → currentPair S hG X U ∈ pairSpace₂ Q j X α₀ α₁) →
      (∀ X, IsLocDomain S j X → currentPair S hG X (isometryConfig S r U) ∈ pairSpace₂ Q j X α₀ α₁) →
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E (isometryConfig S r U) z =
        ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E U z
  grid_covariant : ∀ t : Site (SequenceAverages.N0 S), Blocks.InLat S.L (S.mM + j) t →
    ∀ X, IsLocDomain S j X → SmallLift S X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
      translatePair S t q ∈ pairSpace₂ Q j _ α₀ α₁ → E _ (translatePair S t q) (z + S.ef t) = E X q z
  perm_covariant : ∀ P : SignedPerm, (∀ μ, P.neg μ = false) → ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X,
    ∀ q ∈ pairSpace₂ Q j X α₀ α₁, (∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) →
      permutePair S P q ∈ pairSpace₂ Q j _ α₀ α₁ → E _ (permutePair S P q) (P.applyT z) = E X q z
  interior_local : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
    ∀ q' ∈ pairSpace₂ Q j X α₀ α₁, q.1 = q'.1 →
      (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q.2 b = q'.2 b) → E X q z = E X q' z

/-- A family with the properties of `StepTerms` is a family of regular terms. -/
def StepTerms.toRegularTerms {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}
    {E : TermFamily (N := N) S} (T : StepTerms Q j α₀ α₁ E₀ κ E) :
    RegularTerms Q j α₀ α₁ E₀ κ :=
  ⟨E, T.holo, T.gauge_inv, T.bound, T.sum_covariant, T.grid_covariant, T.perm_covariant, T.interior_local⟩

end RetainedSmallField

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge
  RetainedUnit SequenceOperators RetainedSmallField ActStep

variable {N : ℕ} [NeZero N]

/-! ### The numbers -/

/-- `ᾱ₁ = ½min{γ^f(M), a₆, b/C₁₈}`. -/
def stepα₁ (gf a₆ b : ℝ) : ℝ := 1 / 2 * min gf (min a₆ b)

/-- `ᾱ₀ = ᾱ₁/(5max{1, C₁₈}MB_r)`. -/
def stepα₀ (α₁ C₁₈ M Br : ℝ) : ℝ := α₁ / (5 * max 1 C₁₈ * M * Br)

/-- `E₀ = max{1, 3C_det, 66d(M+1)⁴e^{15κ}}`, `M = L^m`, with `C_det = 2(LM+1)⁴d e^{17(κ₁+1)}N_𝒟C` for `κ₁ = (23/20)κ + 2`
(`DetData.Cdet`). -/
def stepE₀ (F : ActNums) (d L m : ℕ) (κ : ℝ) : ℝ :=
  max 1 (max (3 * (2 * (((L ^ (m + 1) : ℕ) : ℝ) + 1) ^ 4 * (d : ℝ) * Real.exp (17 * (23 / 20 * κ + 2 + 1)) * countND F.RW * F.CL))
    (66 * (d : ℝ) * (((L ^ m : ℕ) : ℝ) + 1) ^ 4 * Real.exp (15 * κ)))

/-- **The numbers of the proof exist for every `M ≥ C(1 + log B_r + log⁺γ⁻¹)`**: `C₂₀e^{-½δ₆M} ≤ ᾱ₀`, with `C` independent of `γ` and `B_r`. -/
theorem step_numbers_linear {L : ℕ} (hL : 2 ≤ L) {CA cg cs cΓ a₆ b C₂₀ δ₆ : ℝ} (hCA : 0 ≤ CA) (hcg : 0 < cg) (hcs : 0 < cs) (hcΓ : 0 < cΓ)
    (ha₆ : 0 < a₆) (hb : 0 < b) (hC₂₀ : 0 < C₂₀) (hδ : 0 < δ₆) (C₁₈ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, 0 < γ → ∀ Br : ℝ, 1 ≤ Br → ∀ M : ℝ, C * (1 + (Real.log Br + max 0 (Real.log γ⁻¹))) ≤ M →
      C₂₀ * Real.exp (-(δ₆ / 2) * M) ≤ stepα₀ (stepα₁ (gamF CA L M cg γ (cs * min γ cΓ / M ^ (2 : ℕ))) a₆ b) C₁₈ M Br := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hmx : 0 < max 1 C₁₈ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min (min (L * cg) 1 / (8 * (1 + CA))) (cs * min 1 cΓ / 2)) (min a₆ b) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ min (L * cg) 1 / (8 * (1 + CA)) := hc.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : c ≤ cs * min 1 cΓ / 2 := hc.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : c ≤ min a₆ b := hc.trans_le (min_le_right _ _)
  obtain ⟨D, hD, H⟩ := exists_linear_pow_mul_exp 6 (half_pos hδ) (C₂₀ * (10 * max 1 C₁₈) / c)
  refine ⟨D, hD, fun γ hγ Br hBr M hM => ?_⟩
  have hB0 : 0 < Br := zero_lt_one.trans_le hBr
  have hlB : 0 ≤ Real.log Br := Real.log_nonneg hBr
  have hs : 0 ≤ Real.log Br + max 0 (Real.log γ⁻¹) := add_nonneg hlB (le_max_left _ _)
  have hM1 : 1 ≤ M := (one_le_mul_of_one_le_of_one_le hD (by linarith only [hs])).trans hM
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  -- `u = min{γ, 1}`, and `e^{-log B_r - log⁺γ⁻¹} ≤ u/B_r`
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = min γ 1 := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact lt_min hγ one_pos
  have hu1 : u ≤ 1 := hu.trans_le (min_le_right _ _)
  have huγ : u ≤ γ := hu.trans_le (min_le_left _ _)
  have hexp : Real.exp (-(Real.log Br + max 0 (Real.log γ⁻¹))) ≤ u / Br := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hB0, div_eq_inv_mul, hu]
    refine mul_le_mul_of_nonneg_left (le_min ?_ (Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_left _ _)))) (by positivity)
    calc Real.exp (-max 0 (Real.log γ⁻¹)) ≤ Real.exp (-Real.log γ⁻¹) := Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))
      _ = γ := by rw [Real.log_inv, neg_neg, Real.exp_log hγ]
  -- the lower bound of `γ^f(M)`
  have hlow : c * u / M ^ (5 : ℕ) ≤ min (gamF CA L M cg γ (cs * min γ cΓ / M ^ (2 : ℕ))) (min a₆ b) := by
    have h5 : 1 ≤ M ^ (5 : ℕ) := one_le_pow₀ hM1
    have hcu : 0 < c * u := mul_pos hc0 hu0
    refine le_min (le_min ?_ ?_) (((div_le_self hcu.le h5).trans (mul_le_of_le_one_right hc0.le hu1)).trans hc3)
    · have hm0 : 0 < min (L * cg) γ := by positivity
      have h1 : 8 * M * (1 + CA * M ^ (4 : ℕ)) ≤ 8 * (1 + CA) * M ^ (5 : ℕ) := by
        have h2 : 1 + CA * M ^ (4 : ℕ) ≤ (1 + CA) * M ^ (4 : ℕ) := by linarith only [one_le_pow₀ (n := 4) hM1]
        calc 8 * M * (1 + CA * M ^ (4 : ℕ)) ≤ 8 * M * ((1 + CA) * M ^ (4 : ℕ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 8 * (1 + CA) * M ^ (5 : ℕ) := by ring
      have h3 : min (L * cg) 1 * u ≤ min (L * cg) γ :=
        le_min ((mul_le_of_le_one_right (by positivity) hu1).trans (min_le_left _ _))
          ((mul_le_of_le_one_left hu0.le (min_le_right _ _)).trans huγ)
      calc c * u / M ^ (5 : ℕ) ≤ min (L * cg) 1 / (8 * (1 + CA)) * u / M ^ (5 : ℕ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hu0.le) (by positivity)
        _ = min (L * cg) 1 * u / (8 * (1 + CA) * M ^ (5 : ℕ)) := by rw [div_mul_eq_mul_div, div_div]
        _ ≤ min (L * cg) γ / (8 * (1 + CA) * M ^ (5 : ℕ)) := div_le_div_of_nonneg_right h3 (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left hm0.le (by positivity) h1
    · have h3 : min 1 cΓ * u ≤ min γ cΓ :=
        le_min ((mul_le_of_le_one_left hu0.le (min_le_left _ _)).trans huγ) ((mul_le_of_le_one_right (by positivity) hu1).trans (min_le_right _ _))
      calc c * u / M ^ (5 : ℕ) ≤ cs * min 1 cΓ / 2 * u / M ^ (5 : ℕ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hu0.le) (by positivity)
        _ = cs * (min 1 cΓ * u) / 2 / M ^ (5 : ℕ) := by ring
        _ ≤ cs * min γ cΓ / 2 / M ^ (5 : ℕ) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hcs.le) two_pos.le) (by positivity)
        _ ≤ cs * min γ cΓ / 2 / M ^ (2 : ℕ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hM1 (by norm_num))
        _ = cs * min γ cΓ / M ^ (2 : ℕ) / 2 := div_right_comm _ _ _
  -- the exponential
  have h1 := (H _ hs M hM).trans hexp
  have h2 : Real.exp (-(δ₆ / 2) * M) ≤ c / (C₂₀ * (10 * max 1 C₁₈)) * (u / Br) / M ^ (6 : ℕ) := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(δ₆ / 2) * M) * M ^ (6 : ℕ)
        = c / (C₂₀ * (10 * max 1 C₁₈)) * (C₂₀ * (10 * max 1 C₁₈) / c * (M ^ (6 : ℕ) * Real.exp (-(δ₆ / 2) * M))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  unfold stepα₀ stepα₁
  calc C₂₀ * Real.exp (-(δ₆ / 2) * M) ≤ C₂₀ * (c / (C₂₀ * (10 * max 1 C₁₈)) * (u / Br) / M ^ (6 : ℕ)) := mul_le_mul_of_nonneg_left h2 hC₂₀.le
    _ = 1 / 2 * (c * u / M ^ (5 : ℕ)) / (5 * max 1 C₁₈ * M * Br) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlow (by norm_num)) (by positivity)

/-- **The numbers of the proof exist**: for all large powers `M` of `L`, `C₂₀e^{-½δ₆M} ≤ ᾱ₀`. -/
theorem step_numbers {L : ℕ} (hL : 2 ≤ L) {CA cg γ cs a₆ b C₁₈ Br C₂₀ δ₆ : ℝ} (hCA : 0 ≤ CA) (hcg : 0 < cg) (hγ : 0 < γ)
    (hcs : 0 < cs) (ha₆ : 0 < a₆) (hb : 0 < b) (hBr : 1 ≤ Br) (hC₂₀ : 0 < C₂₀) (hδ : 0 < δ₆) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → C₂₀ * Real.exp (-(δ₆ / 2) * (L : ℝ) ^ m) ≤
      stepα₀ (stepα₁ (gamF CA L ((L : ℝ) ^ m) cg γ (cs / ((L : ℝ) ^ m) ^ (2 : ℕ))) a₆ b) C₁₈ ((L : ℝ) ^ m) Br := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hu : 0 < min γ 1 := lt_min hγ one_pos
  obtain ⟨C, -, H⟩ := step_numbers_linear hL hCA hcg (div_pos hcs hu) one_pos ha₆ hb hC₂₀ hδ C₁₈
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (C * (1 + (Real.log Br + max 0 (Real.log γ⁻¹)))) hL1
  refine ⟨m₀, fun m hm => ?_⟩
  have h := H γ hγ Br hBr ((L : ℝ) ^ m) (hm₀.le.trans (pow_le_pow_right₀ hL1.le hm))
  rwa [div_mul_cancel₀ _ hu.ne'] at h

/-- `γ_κ = min{γ₀, c_rle^{-2^{17}κ}}`, with `γ₀` the smallest of the numbers in its definition which do not depend on `κ`. -/
def gammaKappa (γ₀ crl κ : ℝ) : ℝ := min γ₀ (crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)))

/-- **`log γ_κ⁻¹ ≤ C(1 + κ)`.** -/
theorem exists_log_gammaKappa_le {γ₀ crl : ℝ} (hcrl : 0 < crl) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 ≤ κ → Real.log (gammaKappa γ₀ crl κ)⁻¹ ≤ C * (1 + κ) := by
  obtain ⟨C, hC0, h1, h2, h3⟩ : ∃ C : ℝ, 0 ≤ C ∧ Real.log γ₀⁻¹ ≤ C ∧ Real.log crl⁻¹ ≤ C ∧ (0 : ℝ) ≤ C :=
    ⟨max 0 (max (Real.log γ₀⁻¹) (Real.log crl⁻¹)), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _), le_max_left _ _⟩
  refine ⟨C + 2 ^ 17, by positivity, fun κ hκ => ?_⟩
  have h4 : 0 ≤ C * κ := mul_nonneg hC0 hκ
  unfold gammaKappa
  rcases min_choice γ₀ (crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ))) with h | h
  · rw [h]; linarith only [h1, h4, hκ]
  · rw [h, mul_inv, Real.log_mul (inv_ne_zero hcrl.ne') (inv_ne_zero (Real.exp_pos _).ne'), ← Real.exp_neg, Real.log_exp]
    linarith only [h2, h4, hκ]

/-! ### The region of the torus setting -/

theorem isInner_univ {S : SeqDom} {n : ℕ} (hΩ : S.Ω (n + 1) = univ) : IsInner S n univ :=
  ⟨hΩ.ge, isCubeUnion_univ S S.mM (n + 1), fun _ _ _ _ w hw => absurd (hΩ.ge (mem_univ w)) hw⟩

theorem bStarΛ_univ (S : SeqDom) (n : ℕ) : bStarΛ S n univ = bStarO S n :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, mem_univ _, mem_univ _⟩⟩

section Step

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}

theorem _root_.CoreLean.RetainedUnit.StepGeometry.IsTorus.inner (hT : 𝒢.IsTorus) : IsInner 𝒢.S n 𝒢.Λ := by
  rw [hT.Λ]; exact isInner_univ (hT.Ω _ le_rfl)

theorem _root_.CoreLean.RetainedUnit.StepGeometry.IsTorus.bs_eq (hT : 𝒢.IsTorus) : 𝒢.bs = bStarΛ 𝒢.S n 𝒢.Λ := by
  rw [hT.Λ, bStarΛ_univ]; exact hT.bs

/-- **The constant of the bound of the family is `E₀`.** -/
theorem FluctStep.E₀new_eq (X : FluctStep 𝔫 𝒢 𝒞) {Br : ℝ} (hBr : 1 ≤ Br) :
    X.E₀new Br hBr = stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR hG)) R₀.L mM κ := by
  have e : ∀ L m, 𝒢.S.L = L → 𝒢.S.mM = m → X.E₀new Br hBr = stepE₀ 𝔫.F (Module.finrank ℝ (JacReal.VR hG)) L m κ := by
    rintro _ _ rfl rfl
    rfl
  exact e _ _ 𝒢.L_eq 𝒢.mM_eq

/-- **The radii `ᾱ₀`, `ᾱ₁` satisfy `eq:fluctuation-space-radii`**, with themselves as the radii of the old terms. -/
theorem spaceRadii (X : FluctStep 𝔫 𝒢 𝒞) (hL : 7 ≤ R₀.L) {Br b a₆ : ℝ} (hBr : 1 ≤ Br) (h₁ : 0 < α₁)
    (e₁ : α₁ = stepα₁ (gamF 𝔫.CA R₀.L ((R₀.L : ℝ) ^ mM) 𝔫.F.cGam' 𝔫.γ 𝔫.csp) a₆ b)
    (e₀ : α₀ = stepα₀ α₁ 𝔫.C₁₈ ((R₀.L : ℝ) ^ mM) Br) : X.SpaceRadii Br α₀ α₁ := by
  have hL7 : (7 : ℝ) ≤ R₀.L := by exact_mod_cast hL
  have hM : (1 : ℝ) ≤ (R₀.L : ℝ) ^ mM := one_le_pow₀ (by linarith only [hL7])
  have hM0 := zero_lt_one.trans_le hM
  have hB0 : 0 < Br := zero_lt_one.trans_le hBr
  have hm1 : (1 : ℝ) ≤ max 1 𝔫.C₁₈ := le_max_left _ _
  have hm0 := zero_lt_one.trans_le hm1
  have hD : 0 < 5 * max 1 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM * Br := by positivity
  have h₀ : 0 < α₀ := by rw [e₀]; exact div_pos h₁ hD
  -- `5max{1, C₁₈}MB_rᾱ₀ = ᾱ₁`
  have e : 5 * (max 1 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM) * (Br * α₀) = α₁ := by
    rw [e₀, stepα₀]; field_simp
  have hmM : 1 ≤ max 1 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM := one_le_mul_of_one_le_of_one_le hm1 hM
  have hBα : 0 < Br * α₀ := mul_pos hB0 h₀
  have h5 : 5 * (Br * α₀) ≤ α₁ := by
    calc 5 * (Br * α₀) ≤ 5 * (max 1 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM) * (Br * α₀) :=
          mul_le_mul_of_nonneg_right (by linarith only [hmM]) hBα.le
      _ = α₁ := e
  have hg : 2 * α₁ ≤ gamF 𝔫.CA R₀.L ((R₀.L : ℝ) ^ mM) 𝔫.F.cGam' 𝔫.γ 𝔫.csp := by
    have h := min_le_left (gamF 𝔫.CA R₀.L ((R₀.L : ℝ) ^ mM) 𝔫.F.cGam' 𝔫.γ 𝔫.csp) (min a₆ b)
    have h' : 2 * α₁ = min (gamF 𝔫.CA R₀.L ((R₀.L : ℝ) ^ mM) 𝔫.F.cGam' 𝔫.γ 𝔫.csp) (min a₆ b) := by rw [e₁, stepα₁]; ring
    linarith only [h, h']
  refine ⟨h₀, h₁, ?_, ?_, ?_, ?_⟩
  · rw [𝒢.L_eq, 𝒢.mM_eq]
    linarith only [h5, hg, h₁]
  · exact mul_le_mul_of_nonneg_right hL7 h₀.le
  · exact mul_le_mul_of_nonneg_right (by linarith only [hL7]) h₁.le
  · calc 5 * 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM * α₀ ≤ 5 * max 1 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM * α₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hM0.le) h₀.le
      _ ≤ 5 * max 1 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM * (Br * α₀) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h₀.le hBr) (by positivity)
      _ = α₁ := by rw [← e]; ring

end Step

end WalkFamilies

end CoreLean

end

end
