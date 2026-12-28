module

public import CoreLean.WilsonLoop.Core.StepPolymerNums
public import CoreLean.WilsonLoop.Core.StepArgNums

@[expose] public section

/-!
# The small terms of `P(X)` against the bound `B₀`

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density` ("The conditions which hold for small `γ`"): the terms of the outer potentials, of the weights, and of the Jacobian of the boundary field
in `P(X)` are at most `β e^{-(23/20)κd(X)}` with an arbitrarily small `β`.

* `ActStep.sum_activity_le`: the sum over the potentials which are collected into `X`; `ActStep.sum_outer_le`, `ActStep.sum_uncut_le`, `ActStep.sum_change_le`: its three uses.
* `exists_gamma_smallTerms`: **the numbers of these terms for small `γ`**, with the bound of the outer field and the number `ϱ = E²/c_h`.
-/

open Filter

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedUnit RetainedSmallField WalkBridge WalkLocal PartitionUnity MultiscaleAverages WalkFamilies
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes

namespace WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)
  (h49 : 49 ≤ S.L) {κ : ℝ} (hκ : 5 * (kappaC + 1) ≤ κ) {X : Finset (stepGrid S hj).Idx} (hX : IsConn X)

include h49 hκ hX

/-- **The sum of the bounds of the potentials which are collected into `X`**, at the rate `23κ/20`. -/
theorem sum_activity_le {ε : ℝ} (hε : 0 ≤ ε) {b : Finset A.cubes.Idx → ℝ} (hb : ∀ Y ∈ domains A.cubes.num, b Y ≤ ε * Real.exp (-(4 / 5 * κ * A.cubes.linSize Y))) :
    ∑ Y ∈ (domains A.cubes.num).filter (fun Y => CubeGrid.activityCentre A.cubes (stepGrid S hj) Y = X), b Y ≤
      activitySumConst κ S.L * ε * Real.exp (-(23 / 20 * κ * (stepGrid S hj).linSize X)) := by
  have h1 : A.cubes.side ∣ (stepGrid S hj).side := pow_dvd_pow _ (Nat.add_le_add_left n.le_succ _)
  have h2 : (stepGrid S hj).side / A.cubes.side = S.L := by
    change S.L ^ (S.mM + (n + 1)) / S.L ^ (S.mM + n) = S.L
    rw [Nat.pow_div (Nat.add_le_add_left n.le_succ _) S.Lpos, show S.mM + (n + 1) - (S.mM + n) = 1 by omega, pow_one]
  refine (Finset.sum_le_sum fun Y hY => hb Y (Finset.mem_filter.1 hY).1).trans ?_
  have k := sum_activityCentre_le (g := A.cubes) (H := stepGrid S hj) h1 (h49.trans h2.ge) hκ hε (b := fun Y => ε * Real.exp (-(4 / 5 * κ * A.cubes.linSize Y)))
    (fun Y _ => mul_nonneg hε (Real.exp_pos _).le) (fun Y _ => le_rfl) hX
  rwa [h2] at k

/-- **The bound of the outer potentials**: those of the step with the bound `a`, and the tail. -/
theorem sum_outer_le {a r κ₀ T₂ : ℝ} (ha : 0 ≤ a) :
    ∑ Y ∈ (domains A.cubes.num).filter (fun Y => CubeGrid.activityCentre A.cubes (stepGrid S hj) Y = X),
        (a * Real.exp (-(4 / 5) * κ * (scaleGrid S n).d Y ∅) + A.tailBound r (4 / 5 * κ) κ₀ T₂ (A.cubes.linSize Y)) ≤
      activitySumConst κ S.L * (a + tailCst F (walkSeq S n mw hmw hC) ((S.L : ℝ) ^ S.mM) CD (4 / 5 * κ) κ₀ * Real.exp (-(F.δI / 16 * r)) * T₂ ^ 2) *
        Real.exp (-(23 / 20 * κ * (stepGrid S hj).linSize X)) := by
  refine A.sum_activity_le h49 hκ hX (add_nonneg ha (mul_nonneg (mul_nonneg (tailCst_nonneg ..) (Real.exp_pos _).le) (sq_nonneg _))) fun Y hY => ?_
  have h1 := A.linSize_cubes (Y := Y) (mem_domains.1 hY)
  have h2 := A.tailBound_le r (4 / 5 * κ) κ₀ T₂ (A.cubes.linSize Y)
  have h3 : -(4 / 5) * κ * (scaleGrid S n).d Y ∅ = -(4 / 5 * κ * A.cubes.linSize Y) := (congrArg (fun z => -(4 / 5) * κ * z) h1.symm).trans (by ring)
  rw [add_mul]
  exact add_le_add (le_of_eq (congrArg (fun z => a * Real.exp z) h3)) h2

/-- **The bound of the terms of the cut and of the uncut walks**, for uncut walks with the bound `a`. -/
theorem sum_uncut_le {a q t : ℝ} (ha : 0 ≤ a) :
    ∑ Y ∈ (domains A.cubes.num).filter (fun Y => CubeGrid.activityCentre A.cubes (stepGrid S hj) Y = X),
        (A.cutBound q (4 / 5 * κ) t (A.cubes.linSize Y) + a * Real.exp (-(4 / 5 * κ * A.cubes.linSize Y))) ≤
      activitySumConst κ S.L * (cutCst F (walkSeq S n mw hmw hC) ((S.L : ℝ) ^ S.mM) CD (4 / 5 * κ) * Real.exp (-(F.δI / 16 * q)) * t ^ 2 + a) *
        Real.exp (-(23 / 20 * κ * (stepGrid S hj).linSize X)) := by
  refine A.sum_activity_le h49 hκ hX (add_nonneg (mul_nonneg (mul_nonneg (cutCst_nonneg ..) (Real.exp_pos _).le) (sq_nonneg _)) ha) fun Y _ => ?_
  rw [add_mul]
  exact add_le_add_left (A.cutBound_le q (4 / 5 * κ) t (A.cubes.linSize Y)) _

/-- **The bound of the terms of the change of the outer field.** -/
theorem sum_change_le {a q t ϱ : ℝ} (ha : 0 ≤ a) (hϱ : 0 < ϱ) :
    ∑ Y ∈ (domains A.cubes.num).filter (fun Y => CubeGrid.activityCentre A.cubes (stepGrid S hj) Y = X),
        2 * (A.cutBound (-1) (4 / 5 * κ) t (A.cubes.linSize Y) + (A.cutBound q (4 / 5 * κ) t (A.cubes.linSize Y) + a * Real.exp (-(4 / 5 * κ * A.cubes.linSize Y)))) / ϱ ≤
      activitySumConst κ S.L * (2 * (cutCst F (walkSeq S n mw hmw hC) ((S.L : ℝ) ^ S.mM) CD (4 / 5 * κ) * Real.exp (-(F.δI / 16 * (-1))) * t ^ 2 +
          (cutCst F (walkSeq S n mw hmw hC) ((S.L : ℝ) ^ S.mM) CD (4 / 5 * κ) * Real.exp (-(F.δI / 16 * q)) * t ^ 2 + a)) / ϱ) *
        Real.exp (-(23 / 20 * κ * (stepGrid S hj).linSize X)) := by
  have h0 : ∀ q, 0 ≤ cutCst F (walkSeq S n mw hmw hC) ((S.L : ℝ) ^ S.mM) CD (4 / 5 * κ) * Real.exp (-(F.δI / 16 * q)) * t ^ 2 := fun q =>
    mul_nonneg (mul_nonneg (cutCst_nonneg ..) (Real.exp_pos _).le) (sq_nonneg _)
  refine A.sum_activity_le h49 hκ hX (div_nonneg (mul_nonneg two_pos.le (add_nonneg (h0 _) (add_nonneg (h0 _) ha))) hϱ.le) fun Y _ => ?_
  have h1 := A.cutBound_le (-1) (4 / 5 * κ) t (A.cubes.linSize Y)
  have h2 := A.cutBound_le q (4 / 5 * κ) t (A.cubes.linSize Y)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h1 (add_le_add_left h2 _)) two_pos.le) hϱ.le).trans_eq (by ring)

end WalkFamilies.ActStep

namespace WilsonLoop

/-- **The numbers of the small terms for small `γ`.** With `E = ϑ_n/g_n` the outer field of the walks is bounded by `T₂ = 2K₂E + 1` and `t_O = (2K₂ + 40A₁/A₀ + 1)E`, and the fields `φ + sδ`
of the terms `𝔚` are allowed for `|s| < ϱ = E²/c_h`. The number `c_h` is small against the constants, the radii `x` of the pairs satisfy `(1 + E²)x ≤ τ`, and then `γ` is small. -/
theorem exists_gamma_smallTerms (D : ThresholdData) (hp₀ : 1 / 2 < D.p₀) (hq₁ : D.q₁ = D.q₀) {K₂ Kt Kc Ku Kj Cr cR cJ β : ℝ} (hK₂ : 0 < K₂) (hKt : 0 ≤ Kt) (hKc : 0 ≤ Kc) (hKu : 0 ≤ Ku)
    (hKj : 0 ≤ Kj) (hCr : 0 ≤ Cr) (hcR : 0 < cR) (hcJ : 0 < cJ) (hβ : 0 < β) :
    ∃ c₀ τ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧ 0 < τ ∧ ∀ {ch : ℝ}, 0 < ch → ch ≤ c₀ → ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem},
      s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → ∀ {n : ℕ}, n < C.k → ∀ {E δ ϱ tO : ℝ}, E = s.ϑ n / s.g n → δ = 2 * s.bdFieldRadius C.k ch (n + 1) → ϱ = E ^ 2 / ch →
        tO = (2 * K₂ + 40 * (D.A₁ / D.A₀) + 1) * E →
        (0 < s.ϑ n ∧ s.ϑ n ≤ 1 / 64 ∧ cJ * δ ≤ s.ϑ n ∧ Kj * (δ / s.ϑ n) ≤ β) ∧ (1 < ϱ ∧ 0 < tO ∧
          ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 1 → (1 + θ) * (K₂ * E + 5 * ((s.g n)⁻¹ * δ)) + ϱ * ((1 + θ) * (5 * ((s.g n)⁻¹ * δ))) < tO) ∧
        ∀ {l₁ l₂ e₁ x : ℝ}, l₁ ≤ Cr * Real.exp (-(cR * C.R (n + 1))) → l₂ ≤ Cr * Real.exp (-(cR * C.R (n + 1))) → e₁ ≤ Cr → 0 ≤ x → (1 + E ^ 2) * x ≤ τ →
          Kt * l₁ * (2 * K₂ * E + 1) ^ 2 ≤ β ∧ Kc * l₂ * tO ^ 2 + Ku * x * tO ^ 2 ≤ β ∧ 2 * (Kc * e₁ * tO ^ 2 + (Kc * l₂ * tO ^ 2 + Ku * x * tO ^ 2)) / ϱ ≤ β := by
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  obtain ⟨a, ha⟩ : ∃ a, a = D.A₁ / D.A₀ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨KO, hKO⟩ : ∃ KO, KO = 2 * K₂ + 40 * a + 1 := ⟨_, rfl⟩
  have hKO0 : 0 < KO := by rw [hKO]; positivity
  -- the constants of the three terms
  obtain ⟨K, hK⟩ : ∃ K, K = Kt * Cr * (2 * K₂ + 1) ^ 2 + Kc * Cr * KO ^ 2 + Ku * KO ^ 2 + 2 * a * (Kj + cJ) + 1 := ⟨_, rfl⟩
  have p1 : 0 ≤ Kt * Cr * (2 * K₂ + 1) ^ 2 := by positivity
  have p2 : 0 ≤ Kc * Cr * KO ^ 2 := by positivity
  have p3 : 0 ≤ Ku * KO ^ 2 := by positivity
  have p4 : 0 ≤ 2 * a * Kj := by positivity
  have p5 : 0 ≤ 2 * a * cJ := by positivity
  have hK1 : 1 ≤ K := by rw [hK]; linarith only [p1, p2, p3, p4, p5]
  have hK0 : 0 < K := one_pos.trans_le hK1
  obtain ⟨b, hb⟩ : ∃ b, b = min 1 β := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; exact lt_min one_pos hβ
  have hbβ : b ≤ β := by rw [hb]; exact min_le_right _ _
  have hb1 : b ≤ 1 := by rw [hb]; exact min_le_left _ _
  refine ⟨b / (4 * K), b / (4 * K), by positivity, ?_, by positivity, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hb1, hK1]
  intro ch hch hchc
  have hchK : ch * K ≤ b / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hchc hK0.le
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hch1 : ch ≤ 1 / 4 := by
    have h1 := le_mul_of_one_le_right hch.le hK1
    linarith only [h1, hchK, hb1]
  obtain ⟨γ₁, g1, g1', H₁⟩ := exists_gamma_outer D (by linarith only [hp₀]) hq₁ (E₁ := 1) (cR := cR) (Ct := K) (Cs := 0) (cs := 1) hcR hK0.le le_rfl one_pos
  obtain ⟨γ₂, g2, -, H₂⟩ := exists_gamma_thresholds D hp₀ (K := 1) (c₁ := 1) (b := min (1 / 64) (b / 4)) one_pos one_pos (lt_min (by norm_num) (by positivity))
  refine ⟨min γ₁ γ₂, lt_min g1 g2, (min_le_left _ _).trans_lt g1', fun γ hγ hγ5 {s C} hs {n} hn {E δ ϱ tO} hE hδ hϱ htO => ?_⟩
  obtain ⟨-, h2, -, h4, -⟩ := H₁ γ hγ (hγ5.trans (min_le_left _ _)) hs hn
  have h5 := (H₂ γ hγ (hγ5.trans (min_le_right _ _)) hs hn.le).1
  rw [one_mul, one_mul] at h5
  have hg0 : 0 < s.g n := (hs.ĝ_pos n hn.le).trans_le (hs.ĝ_le_g n hn.le)
  rw [← hE] at h2 h4
  have hE0 : 0 < E := one_pos.trans_le h2
  have hϑe : s.ϑ n = E * s.g n := by rw [hE]; exact (div_mul_cancel₀ _ hg0.ne').symm
  have hϑ0 : 0 < s.ϑ n := by rw [hϑe]; positivity
  have hεe : s.ϑ n = a * s.ε n := by rw [ha]; exact hs.ϑ_eq n hn.le
  have hε0 : 0 < s.ε n := pos_of_mul_pos_right (hεe ▸ hϑ0) ha0.le
  -- the radius of the boundary field against the threshold
  have hδe : δ = 2 * ch * a * (s.g n / E) := by
    rw [hδ]
    unfold StepNumbers.bdFieldRadius
    rw [Nat.add_sub_cancel, min_eq_left hn.le]
    have e1 : s.ε n = E * s.g n / a := by rw [← hϑe, hεe]; field_simp
    rw [e1]
    field_simp
  have hδ1 : (s.g n)⁻¹ * δ = 2 * ch * a / E := by rw [hδe]; field_simp
  have hδ2 : δ / s.ϑ n = 2 * ch * a / E ^ 2 := by rw [hδe, hϑe]; field_simp
  have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ h2
  have hE20 : 0 < E ^ 2 := by positivity
  have hδ3 : δ / s.ϑ n ≤ 2 * ch * a := by rw [hδ2]; exact div_le_self (by positivity) hE2
  have hKle : ∀ {y : ℝ}, y ≤ K → ch * y ≤ b / 4 := fun hy => (mul_le_mul_of_nonneg_left hy hch.le).trans hchK
  have hδ0 : 0 ≤ (s.g n)⁻¹ * δ := by rw [hδ1]; positivity
  have hch4 : 2 * ch * a ≤ 2 * a := by
    have h1 := mul_le_mul_of_nonneg_right hch1 ha0.le
    linarith only [h1, ha0]
  rw [← ha, ← hKO] at htO
  have htO0 : 0 < tO := by rw [htO]; positivity
  refine ⟨⟨hϑ0, h5.trans (min_le_left _ _), ?_, ?_⟩, ⟨?_, htO0, fun {θ} hθ hθ1 => ?_⟩, fun {l₁ l₂ e₁ x} hl₁ hl₂ he₁ hx hxτ => ?_⟩
  · have h6 := mul_le_mul_of_nonneg_left hδ3 hcJ.le
    have h7 : ch * (2 * a * cJ) ≤ b / 4 := hKle (by rw [hK]; linarith only [p1, p2, p3, p4])
    have h8 : cJ * (δ / s.ϑ n) ≤ 1 := by linarith only [h6, h7, hb1]
    rw [← mul_div_assoc, div_le_one hϑ0] at h8
    exact h8
  · have h6 := mul_le_mul_of_nonneg_left hδ3 hKj
    have h7 : ch * (2 * a * Kj) ≤ b / 4 := hKle (by rw [hK]; linarith only [p1, p2, p3, p5])
    linarith only [h6, h7, hbβ, hb0]
  · rw [hϱ, lt_div_iff₀ hch]
    linarith only [hch1, hE2]
  · -- the bound of the outer field
    have e1 : ϱ * ((1 + θ) * (5 * ((s.g n)⁻¹ * δ))) = (1 + θ) * (10 * a * E) := by rw [hϱ, hδ1]; field_simp; ring
    have e2 : (s.g n)⁻¹ * δ ≤ 2 * a * E := by
      rw [hδ1]
      exact (div_le_self (by positivity) h2).trans (hch4.trans (le_mul_of_one_le_right (by positivity) h2))
    have e3 : K₂ * E + 5 * ((s.g n)⁻¹ * δ) + 10 * a * E ≤ (K₂ + 20 * a) * E := by linarith only [e2]
    have e4 : 0 ≤ K₂ * E + 5 * ((s.g n)⁻¹ * δ) + 10 * a * E := by positivity
    have e5 := mul_le_mul_of_nonneg_right (by linarith only [hθ1] : 1 + θ ≤ 2) e4
    rw [e1, ← mul_add, htO, hKO]
    linarith only [e3, e5, hE0]
  · -- the small terms
    obtain ⟨l, hl⟩ : ∃ l, l = Real.exp (-(cR * C.R (n + 1))) := ⟨_, rfl⟩
    have hl0 : 0 ≤ l := by rw [hl]; exact (Real.exp_pos _).le
    rw [← hl] at hl₁ hl₂ h4
    have hKl : ∀ {y : ℝ}, y ≤ K → y * (l * E ^ 2) ≤ b / 4 := fun {y} hy => by
      have h6 := mul_le_mul_of_nonneg_right hy (mul_nonneg hl0 hE20.le)
      have h7 := h5.trans (min_le_right _ _)
      linarith only [h6, h7, h4]
    have hT : (2 * K₂ * E + 1) ^ 2 ≤ (2 * K₂ + 1) ^ 2 * E ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [h2]) 2
    have q1 : Kt * l₁ * (2 * K₂ * E + 1) ^ 2 ≤ b / 4 := by
      have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl₁ hKt) (sq_nonneg (2 * K₂ * E + 1))
      have h7 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ Kt * (Cr * l))
      have h8 := hKl (y := Kt * Cr * (2 * K₂ + 1) ^ 2) (by rw [hK]; linarith only [p2, p3, p4, p5])
      linarith only [h6, h7, h8]
    have q2 : Kc * l₂ * tO ^ 2 ≤ b / 4 := by
      have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl₂ hKc) (sq_nonneg tO)
      have h8 := hKl (y := Kc * Cr * KO ^ 2) (by rw [hK]; linarith only [p1, p3, p4, p5])
      refine h6.trans (le_trans (le_of_eq ?_) h8)
      rw [htO]; ring
    have q3 : Ku * x * tO ^ 2 ≤ b / 4 := by
      have h6 : x * E ^ 2 ≤ b / (4 * K) := by linarith only [hxτ, hx]
      have h7 := mul_le_mul_of_nonneg_left h6 p3
      have h8 : Ku * KO ^ 2 * (b / (4 * K)) ≤ K * (b / (4 * K)) := mul_le_mul_of_nonneg_right (by rw [hK]; linarith only [p1, p2, p4, p5]) (by positivity)
      have h9 : K * (b / (4 * K)) = b / 4 := by field_simp
      refine le_trans (le_of_eq ?_) (h7.trans (h8.trans h9.le))
      rw [htO]; ring
    refine ⟨by linarith only [q1, hbβ, hb0], by linarith only [q2, q3, hbβ, hb0], ?_⟩
    rw [div_le_iff₀ (by rw [hϱ]; positivity)]
    have q4 : Kc * e₁ * tO ^ 2 ≤ b / 4 * ϱ := by
      have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he₁ hKc) (sq_nonneg tO)
      have h8 := mul_le_mul_of_nonneg_right (hKle (y := Kc * Cr * KO ^ 2) (by rw [hK]; linarith only [p1, p3, p4, p5])) (by positivity : 0 ≤ E ^ 2 / ch)
      refine h6.trans (le_trans (le_of_eq ?_) (h8.trans_eq (by rw [hϱ])))
      rw [htO]; field_simp
    have hϱ1 : 4 ≤ ϱ := by
      rw [hϱ, le_div_iff₀ hch]
      linarith only [hch1, hE2]
    have h7 := mul_le_mul_of_nonneg_left hϱ1 hb0.le
    have h8 := mul_le_mul_of_nonneg_right hbβ ((by norm_num : (0 : ℝ) ≤ 4).trans hϱ1)
    linarith only [q2, q3, q4, h7, h8, hb0]

end WilsonLoop

end CoreLean

end
