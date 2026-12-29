module

public import CoreLean.WilsonLoop.Core.CollectionDepths
public import CoreLean.WilsonLoop.Core.RelicReach
public import CoreLean.WilsonLoop.Core.SmallCouplings

@[expose] public section

/-!
# The numbers of the old terms in the potentials of a step for small `γ`

Core (`BALABAN_CORE.tex`), the proof of `prop:inner-exponent` (the sizes of the potentials of the old terms) and of `thm:step-density` ("The conditions which hold for small `γ`").
The old `𝐑`-terms which are not collected lie in the layers up to `j + D_j`, with the depths `D_j` of `lem:collection-depth`; the sum over the scales is bounded by a power of the
coupling since `ϱ_j ≤ ĝ_j^{κ₀}` with `κ₀ > 5`.

* `layer_term_le`: the term of one scale.
* `exists_gamma_oldTerms`: **for small `γ` the numbers `ε₃`, `ε₄`, `ε₅` of the old `𝐑`-terms, of the weight of the couplings, and of the old boundary and relic terms are at most a
  given number.**
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages

/-- **The factor of one scale**: `L^{4m}q^e ≤ L^{5D}2^{-m}` for `m = n - j` and `e = n - min(n, j + D - 1) - 1`, if `L⁴q ≤ ½`. -/
theorem layer_term_le {L q : ℝ} (hL : 2 ≤ L) (hq : 0 ≤ q) (hLq : L ^ 4 * q ≤ 1 / 2) {n j D : ℕ} (hj : j ≤ n) (hD : 1 ≤ D) :
    L ^ (4 * (n - j)) * q ^ (n - min n (j + D - 1) - 1) ≤ L ^ (5 * D) * (1 / 2) ^ (n - j) := by
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hL0 : 0 < L := by linarith only [hL]
  -- `1 ≤ L^D 2^{-a}` for `a ≤ D`
  have h2 : ∀ {a : ℕ}, a ≤ D → 1 ≤ L ^ D * (1 / 2) ^ a := fun {a} ha => by
    have h1 : (2 : ℝ) ^ a ≤ L ^ D := (pow_le_pow_left₀ zero_le_two hL a).trans (pow_le_pow_right₀ hL1 ha)
    rw [one_div, inv_pow]
    exact (one_le_div (by positivity)).2 h1
  rcases le_or_gt n (j + D - 1) with h | h
  · have e : n - min n (j + D - 1) - 1 = 0 := by omega
    rw [e, pow_zero, mul_one]
    have h3 : n - j ≤ D := by omega
    calc L ^ (4 * (n - j)) ≤ L ^ (4 * D) := pow_le_pow_right₀ hL1 (by omega)
      _ ≤ L ^ (4 * D) * (L ^ D * (1 / 2) ^ (n - j)) := le_mul_of_one_le_right (by positivity) (h2 h3)
      _ = L ^ (5 * D) * (1 / 2) ^ (n - j) := by rw [← mul_assoc, ← pow_add]; congr 2; ring
  · have e : n - min n (j + D - 1) - 1 = n - j - D := by omega
    have e1 : n - j = D + (n - j - D) := by omega
    obtain ⟨m, hm⟩ : ∃ m, m = n - j - D := ⟨_, rfl⟩
    rw [e, ← hm, e1, ← hm]
    calc L ^ (4 * (D + m)) * q ^ m = L ^ (4 * D) * (L ^ 4 * q) ^ m := by rw [mul_pow, ← pow_mul, mul_add, pow_add, mul_assoc]
      _ ≤ L ^ (4 * D) * (1 / 2) ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLq m) (by positivity)
      _ ≤ L ^ (4 * D) * (1 / 2) ^ m * (L ^ D * (1 / 2) ^ D) := le_mul_of_one_le_right (by positivity) (h2 le_rfl)
      _ = L ^ (5 * D) * (1 / 2) ^ (D + m) := by
        rw [show 5 * D = 4 * D + D by ring, pow_add, pow_add]
        ring

/-- `Σ_{j ≤ n} 2^{-(n-j)} ≤ 2`. -/
theorem sum_half_pow_le (n : ℕ) (T : Finset (Fin (n + 1))) : ∑ j ∈ T, (1 / 2 : ℝ) ^ (n - (j : ℕ)) ≤ 2 := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ => by positivity).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun j => (1 / 2 : ℝ) ^ (n - j)]
  have h := sum_range_reflect (fun j => (1 / 2 : ℝ) ^ j) (n + 1)
  refine le_trans (le_of_eq ((sum_congr rfl fun j _ => ?_).trans h)) (sum_geometric_two_le (n + 1))
  rw [Nat.add_sub_cancel]

/-- **The old terms in the potentials of a step for small `γ`.** Let `η₀ ≤ C_ηϑ_n` be the number of the source, `η = 2L³η₀`, and `t_* ≥ cα_{0,n}`. Then `η` is small against `t_*`,
and the numbers of the three kinds of old terms have a sum of at most `τ`. -/
theorem exists_gamma_oldTerms (D : ThresholdData) (hp₀ : 0 ≤ D.p₀) (hq : D.p₀ + 2 < D.q₀) (hq₁ : D.q₁ = D.q₀) (L e : ℕ) {δ κ₀ KD f c cζ βw B₀ Cη ct τ : ℝ} (hδ : 0 < δ) (hκ₀ : 5 < κ₀)
    (hf : 0 < f) (hc : 0 < c) (hcζ : 0 ≤ cζ) (hβw : 0 ≤ βw) (hB₀ : 0 ≤ B₀) (hCη : 0 ≤ Cη) (hct : 0 < ct) (hτ : 0 < τ) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → C.eM = e →
      (∀ j, j + 2 ≤ C.k → C.eR j ≤ C.eR (j + 2) + 1) ∧ ∀ {n : ℕ}, n + 1 ≤ C.k → ∀ {S : SeqDom}, S.L = C.L → ∀ {F : RetainedUnit.WalkNums}, F.δ = δ →
        (L : ℝ) ^ 12 * layerOmega S F ≤ 1 / 2 →
        ∀ {R : CollectionRadii}, R.depthConstant { D with γ := γ, γ_pos := hγ } C f c ≤ KD → (∀ j ≤ n, R.ρ₀ j = s.α₀ j / f) → (∀ j ≤ n, R.ρ₁ j = s.α₁ j / f) →
          (∀ j ≤ n, R.ρ₂ j = c * R.ρ₀ j) →
        ∀ {ϱ : ℕ → ℝ}, (∀ j ≤ n, 0 ≤ ϱ j ∧ ϱ j ≤ s.ĝ j ^ κ₀) → ∀ (T : Finset (Fin (n + 1))) {η₀ η ts : ℝ}, 0 < η₀ → η₀ ≤ Cη * s.ϑ n → η = 2 * (S.L : ℝ) ^ 3 * η₀ → ct * s.α₀ n ≤ ts →
          0 < η ∧ 2 * η ≤ ts ∧ weightRho S cζ η₀ ≤ 1 / 512 ∧
          ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 512 → ∀ {Kb : ℕ → ℝ}, (∀ i, Kb i ≤ 2 * B₀ * relicCount C s.ĝ i) → ∃ ε₃ ε₄ ε₅ : ℝ,
            2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) * (∑ j ∈ T, (C.L : ℝ) ^ (4 * (n -
                (j : ℕ))) * ((C.L : ℝ) ^ 3 * layerOmega S F) ^ (n - min n
                ((j : ℕ) + R.depth C j - 1) - 1) *
              ϱ j) ≤ ε₃ ∧
            2 ^ 50 * PolymerGrid.D7 * ((C.L : ℝ) ^ C.eM) ^ 4 * (C.L : ℝ) ^ 8 * βw * weightRho S cζ η₀ * (x + 10 * weightRho S cζ η₀) ≤ ε₄ ∧
            2 ^ 27 * (1 + 3 * cζ) * (η / ts) * (nearFactor S n F (4 * Label.reach C n) * ∑ i : Fin (n + 1), (C.L : ℝ) ^ (4 * (n - (i : ℕ))) *
              ((C.L : ℝ) ^ 3 * layerOmega S F) ^ (n - (i : ℕ) - 1) * (B₀ * (2 * PolymerGrid.D7) +
                  (Kb i + (C.L : ℝ) ^ 4 * Kb ((i : ℕ) - 1))) + PolymerGrid.D7 * B₀) ≤ ε₅ ∧
            0 ≤ ε₃ + ε₄ + ε₅ ∧ ε₃ + ε₄ + ε₅ ≤ τ := by
  have hD := PolymerGrid.D7_pos
  have hA₀ := D.A₀_pos
  have hC₀ := D.Cα₀_pos
  have hq0 : 0 ≤ D.q₀ := by linarith only [hp₀, hq]
  -- the constants of the three terms
  obtain ⟨M, hM⟩ : ∃ x : ℝ, x = (L : ℝ) ^ e := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨KD', hKD'⟩ : ∃ x : ℝ, x = max KD 0 := ⟨_, rfl⟩
  have hKD0 : 0 ≤ KD' := hKD' ▸ le_max_right _ _
  obtain ⟨K₃, hK₃⟩ : ∃ x : ℝ, x = 2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (KD' ^ 5 * 2) := ⟨_, rfl⟩
  obtain ⟨Kρ, hKρ⟩ : ∃ x : ℝ, x = (2 + cζ) * (1 / 5 * (L : ℝ) ^ 2 * Cη) := ⟨_, rfl⟩
  obtain ⟨K₄, hK₄⟩ : ∃ x : ℝ, x = 2 ^ 50 * PolymerGrid.D7 * M ^ 4 * (L : ℝ) ^ 8 * βw * Kρ := ⟨_, rfl⟩
  obtain ⟨K₅, hK₅⟩ : ∃ x : ℝ, x = 2 ^ 27 * (1 + 3 * cζ) * (2 * B₀ + PolymerGrid.D7 * B₀) := ⟨_, rfl⟩
  obtain ⟨Kη, hKη⟩ : ∃ x : ℝ, x = 2 * (L : ℝ) ^ 3 * Cη / ct := ⟨_, rfl⟩
  have hK₃0 : 0 ≤ K₃ := by rw [hK₃]; positivity
  have hKρ0 : 0 ≤ Kρ := by rw [hKρ]; positivity
  have hK₄0 : 0 ≤ K₄ := by rw [hK₄]; positivity
  have hK₅0 : 0 ≤ K₅ := by rw [hK₅]; positivity
  have hKη0 : 0 ≤ Kη := by rw [hKη]; positivity
  obtain ⟨σ, hσ, σ1, σ2, σ3, σ4⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ 1 / (2 * (Kη + 1)) ∧ x ≤ 1 / (512 * (Kρ + 1)) ∧ x ≤ τ / (3 * (K₄ + 1)) ∧ x ≤ τ / (3 * (K₃ + K₅ + 1) * (Kη + 1)) := by
    refine ⟨min (1 / (2 * (Kη + 1))) (min (1 / (512 * (Kρ + 1))) (min (τ / (3 * (K₄ + 1))) (τ / (3 * (K₃ + K₅ + 1) * (Kη + 1))))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨γ₁, g1, g1', H₁⟩ := exists_gamma_sizes D hp₀ hq hq₁ (a := 1) (b := 0) (κ₀ := 1) le_rfl le_rfl one_pos hσ
  obtain ⟨γ₂, g2, -, H₂⟩ := exists_gamma_near D hδ L
  refine ⟨min γ₁ (min γ₂ (Real.exp (-(1 / 2)))), by positivity, (min_le_left _ _).trans_lt g1', fun γ hγ hγ5 {s C} hs hCL hCe => ?_⟩
  have hγe : γ ≤ Real.exp (-(1 / 2)) := hγ5.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hRR, -, H₂⟩ := H₂ γ hγ (hγ5.trans ((min_le_right _ _).trans (min_le_left _ _))) hs hCL
  refine ⟨hRR, fun {n} hn {S} hSL {F} hF hω {R} hKD hρ₀ hρ₁ hρ₂ {ϱ} hϱ T
      {η₀ η ts} hη₀ hη₀' hη hts => ?_⟩
  obtain ⟨⟨p1, p2, -, -⟩, -, -, -, s1, -, -, -, -, s2, -, -⟩ := H₁ γ hγ (hγ5.trans (min_le_left _ _)) hs hn
  have hL3 : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
  have hLL : (L : ℝ) = C.L := by rw [hCL]
  have hSL' : (S.L : ℝ) = C.L := by rw [hSL]
  have hL0 : (0 : ℝ) < C.L := by linarith only [hL3]
  have hw0 : 0 < layerOmega S F := Real.exp_pos _
  -- the source against the radius
  have hts0 : 0 < ts := (mul_pos hct p2).trans_le hts
  have hη0 : 0 < η := by rw [hη, hSL']; positivity
  have hηts : η / ts ≤ Kη * σ := by
    rw [div_le_iff₀ hts0]
    calc η ≤ 2 * (C.L : ℝ) ^ 3 * (Cη * (σ * s.α₀ n)) := by rw [hη, hSL']; gcongr; exact hη₀'.trans (mul_le_mul_of_nonneg_left s2 hCη)
      _ = Kη * σ * (ct * s.α₀ n) := by rw [hKη, hLL]; field_simp
      _ ≤ Kη * σ * ts := mul_le_mul_of_nonneg_left hts (by positivity)
  have hηts0 : 0 ≤ η / ts := (div_pos hη0 hts0).le
  have hKσ : Kη * σ ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (by positivity)).1 σ1
    linarith only [h1, hσ]
  have hρw : weightRho S cζ η₀ ≤ Kρ * σ := by
    unfold weightRho
    calc (2 + cζ) * (1 / 5 * (S.L : ℝ) ^ 2 * η₀) ≤ (2 + cζ) * (1 / 5 * (S.L : ℝ) ^ 2 * (Cη * σ)) := by gcongr; exact hη₀'.trans (mul_le_mul_of_nonneg_left s1 hCη)
      _ = Kρ * σ := by rw [hKρ, hLL, hSL']; ring
  have hρw0 : 0 ≤ weightRho S cζ η₀ := by unfold weightRho; positivity
  have hρw1 : weightRho S cζ η₀ ≤ 1 / 512 := by
    have h1 := (le_div_iff₀ (by positivity)).1 σ2
    linarith only [h1, hσ, hρw]
  refine ⟨hη0, ?_, hρw1, fun {x} hx0 hx {Kb} hKb => ?_⟩
  · have h1 := (div_le_iff₀ hts0).1 (hηts.trans hKσ)
    linarith only [h1]
  -- the factor of a layer
  have hq4 : (C.L : ℝ) ^ 4 * ((C.L : ℝ) ^ 3 * layerOmega S F) ≤ 1 / 2 := by
    refine le_trans (le_of_eq_of_le (by ring : _ = (C.L : ℝ) ^ 7 * layerOmega S F) ?_) (hLL ▸ hω)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hL3]) (by norm_num)) hw0.le
  have hq00 : 0 ≤ (C.L : ℝ) ^ 3 * layerOmega S F := by positivity
  -- the `𝐑`-terms
  have hS3 : ∑ j ∈ T, (C.L : ℝ) ^ (4 * (n - (j : ℕ))) * ((C.L : ℝ) ^ 3 * layerOmega S F) ^
      (n - min n ((j : ℕ) + R.depth C j - 1) - 1) * ϱ j ≤ KD' ^ 5 * 2 := by
    refine le_trans (sum_le_sum fun j _ => ?_) (le_of_eq_of_le (mul_sum T (fun j : Fin (n + 1) => (1 / 2 : ℝ) ^ (n - (j : ℕ))) (KD' ^ 5)).symm
      (mul_le_mul_of_nonneg_left (sum_half_pow_le n T) (by positivity)))
    have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.2
    have hjk : (j : ℕ) ≤ C.k := hjn.trans (Nat.le_of_succ_le hn)
    have hg := hs.ĝ_pos j hjk
    have hg1 : s.ĝ j ≤ 1 := (hs.ĝ_le j hjk).trans (hγe.trans (Real.exp_le_one_iff.2 (by norm_num)))
    obtain ⟨hϱ0, hϱ1⟩ := hϱ j hjn
    have hdep : (C.L : ℝ) ^ R.depth C j ≤ KD' / s.ĝ j :=
      (R.pow_depth_le hs hγe hq0 (hq₁.symm ▸ hq0) hf hc hjk (hρ₀ j hjn) (hρ₁ j hjn) (hρ₂ j hjn)).trans (div_le_div_of_nonneg_right (hKD.trans (hKD' ▸ le_max_left _ _)) hg.le)
    have h1 := layer_term_le (n := n) (j := j) (D := R.depth C j) (by linarith only [hL3]) hq00 hq4 hjn ((by norm_num : 1 ≤ 2).trans (R.two_le_depth j))
    have h2 : (C.L : ℝ) ^ (5 * R.depth C j) * ϱ j ≤ KD' ^ 5 := by
      have h3 : s.ĝ j ^ κ₀ ≤ s.ĝ j ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by exact_mod_cast hκ₀.le)
      calc (C.L : ℝ) ^ (5 * R.depth C j) * ϱ j ≤ (KD' / s.ĝ j) ^ 5 * s.ĝ j ^ (5 : ℕ) := by
            rw [mul_comm 5, pow_mul]
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) hdep 5) (hϱ1.trans h3) hϱ0 (by positivity)
        _ = KD' ^ 5 := by rw [div_pow]; field_simp
    calc (C.L : ℝ) ^ (4 * (n - (j : ℕ))) * ((C.L : ℝ) ^ 3 * layerOmega S F) ^ (n - min n
        ((j : ℕ) + R.depth C j - 1) - 1) * ϱ j
        ≤ (C.L : ℝ) ^ (5 * R.depth C j) * (1 / 2) ^ (n - (j : ℕ)) * ϱ j := mul_le_mul_of_nonneg_right h1 hϱ0
      _ = (C.L : ℝ) ^ (5 * R.depth C j) * ϱ j * (1 / 2) ^ (n - (j : ℕ)) := by ring
      _ ≤ KD' ^ 5 * (1 / 2) ^ (n - (j : ℕ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
  -- the near terms
  have hrc : ∀ i, 0 ≤ relicCount C s.ĝ i := fun i => by unfold relicCount; positivity
  have hS5 := H₂ hn hSL hF hω (B₀ := 2 * B₀) (by positivity) (Nc := fun i => B₀ * (2 * PolymerGrid.D7) + (Kb i + (C.L : ℝ) ^ 4 * Kb ((i : ℕ) - 1))) fun i => by
    have h1 := hKb i
    have h2 := mul_le_mul_of_nonneg_left (hKb ((i : ℕ) - 1)) (by positivity : 0 ≤ (C.L : ℝ) ^ 4)
    have h3 : 0 ≤ B₀ * (2 * PolymerGrid.D7) := by positivity
    linarith only [h1, h2, h3]
  rw [hSL'] at hS5
  refine ⟨K₃ * (Kη * σ), K₄ * σ, K₅ * (Kη * σ), ?_, ?_, ?_, by positivity, ?_⟩
  · rw [hK₃]
    calc _ ≤ 2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) * (KD' ^ 5 * 2) := mul_le_mul_of_nonneg_left hS3 (by positivity)
      _ = 2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (KD' ^ 5 * 2) * (η / ts) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hηts (by positivity)
  · have h1 : x + 10 * weightRho S cζ η₀ ≤ 1 := by linarith only [hx, hρw1]
    rw [hK₄, hM, hCe, ← hLL]
    have h2 : 0 ≤ 2 ^ 50 * PolymerGrid.D7 * ((L : ℝ) ^ e) ^ 4 * (L : ℝ) ^ 8 * βw := by positivity
    calc _ ≤ 2 ^ 50 * PolymerGrid.D7 * ((L : ℝ) ^ e) ^ 4 * (L : ℝ) ^ 8 * βw * weightRho S cζ η₀ * 1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h2 hρw0)
      _ ≤ 2 ^ 50 * PolymerGrid.D7 * ((L : ℝ) ^ e) ^ 4 * (L : ℝ) ^ 8 * βw * (Kρ * σ) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hρw h2
      _ = _ := by ring
  · rw [hK₅]
    calc _ ≤ 2 ^ 27 * (1 + 3 * cζ) * (η / ts) * (2 * B₀ + PolymerGrid.D7 * B₀) := mul_le_mul_of_nonneg_left (add_le_add_left hS5 _) (by positivity)
      _ = 2 ^ 27 * (1 + 3 * cζ) * (2 * B₀ + PolymerGrid.D7 * B₀) * (η / ts) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hηts (by positivity)
  · have h1 := (le_div_iff₀ (by positivity)).1 σ3
    have h2 := (le_div_iff₀ (by positivity)).1 σ4
    have h3 : (K₃ + K₅) * (Kη * σ) ≤ τ / 3 := by
      have h4 : (K₃ + K₅) * (Kη * σ) ≤ (K₃ + K₅ + 1) * ((Kη + 1) * σ) :=
        mul_le_mul (by linarith only []) (mul_le_mul_of_nonneg_right (by linarith only []) hσ.le) (by positivity) (by linarith only [hK₃0, hK₅0])
      linarith only [h2, h4]
    linarith only [h1, h3, hσ, hτ]

end CoreLean.WilsonLoop

end
