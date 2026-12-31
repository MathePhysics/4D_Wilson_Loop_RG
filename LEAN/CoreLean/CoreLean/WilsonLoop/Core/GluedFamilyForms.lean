module

public import CoreLean.WilsonLoop.Core.GluedFamilyTwist
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm
public import CoreLean.WilsonLoop.GaugeGroup.ExpUnitary
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryComplexified

/-!
# Holomorphy and reality in the zone

Core `eq:third-pair-gauge`, `eq:third-zone-field` and `lem:membership-twist`. The
transition is read only on its domain. In the third form only the current and the
values of the two lower forms on the star of the bond are needed.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete

variable {N n : ℕ} {G : GaugeGroup N} {r a : ℝ} {z : ℂ} {X : Finset (Site n)}
  {U : Config N n} {b : Fin 4 × Site n}

/-- The common logarithm chart for a transition, in the direction outer to inner. -/
def ZoneLogChart (G : GaugeGroup N) (r : ℝ) : Prop :=
  r ≤ 1 ∧ ∀ v ∈ G.complexified, ‖(v : Matrix (Fin N) (Fin N) ℂ) - 1‖ < r →
    (1 / Complex.I : ℂ) • LogM (v : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC ∧
    (v ∈ G.carrier → (1 / Complex.I : ℂ) • LogM (v : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)

/-- A single chart works throughout the family (`lem:logarithm`). -/
theorem exists_zoneLogChart [CompactSpace G.carrier] (hG : G.LieInput) :
    ∃ r > 0, ZoneLogChart G r := by
  obtain ⟨s,hs,h⟩ := Metric.eventually_nhds_iff.mp
    (GaugeGroup.eventually_logM_mem_lieC_of_mem_complexified G)
  refine ⟨min s (1/4), by positivity, (min_le_right _ _).trans (by norm_num), ?_⟩
  intro v hv hv'
  obtain ⟨hvs,hv₄⟩ := lt_min_iff.mp hv'
  have h1 := hv₄.trans (by norm_num : (1:ℝ)/4 < 1)
  have hB : (1 / Complex.I : ℂ) • LogM (v : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).smul_mem _ (h (by rw [dist_eq_norm]; exact hvs) v hv rfl)
  refine ⟨hB, fun hvr ↦ GaugeGroup.mem_lie_of_expU_mem_unitaryGroup hB ?_ ?_⟩
  · rw [norm_smul_logM]
    refine (norm_logM_le_div h1).trans_lt (lt_of_le_of_lt ?_
      (show (1:ℝ)/2 < Real.log 2 by linarith only [Real.log_two_gt_d9]))
    rw [div_le_iff₀ (sub_pos.2 h1)]
    linarith only [hv₄]
  · rw [expU_I_smul_logM h1]
    exact G.unitary _ hvr

/-- The logarithm extended by zero off the zone. -/
def zoneLog (E : Finset (Site n)) (v : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Form0 N n :=
  fun x ↦ if x ∈ E then (1 / Complex.I : ℂ) • LogM (v x : Matrix (Fin N) (Fin N) ℂ) else 0

/-- Analyticity needs no extension of the transformation beyond the zone. -/
theorem analyticAt_zoneLog {v : ℂ → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hv : ∀ x ∈ X, AnalyticAt ℂ (fun t ↦ (v t x : Matrix (Fin N) (Fin N) ℂ)) z)
    (hs : ∀ x ∈ X, ‖(v z x : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1) (x : Site n) :
    AnalyticAt ℂ (fun t ↦ zoneLog X (v t) x) z := by
  by_cases hx : x ∈ X
  · simp only [zoneLog, ite_eq_left hx]
    exact ((analyticOnNhd_LogM _ (hs x hx)).comp_of_eq (hv x hx) rfl).fun_const_smul
  · simp only [zoneLog, ite_eq_right hx]
    exact analyticAt_const

section Family

variable {W : ℂ → Config N n} {A J : ℂ → Form1 N n} {F : ℂ → SecondEntryForms N n}
  {u : ℂ → Form0 N n}

/-- The first form is holomorphic in both logarithm charts. -/
theorem analyticAt_twistedFirst [NeZero N] (ha : 0 < a)
    (hW : AnalyticAt ℂ (fun t ↦ (W t b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z)
    (hA : AnalyticAt ℂ (fun t ↦ A t b.1 b.2) z)
    (hu : ∀ x, AnalyticAt ℂ (fun t ↦ u t x) z)
    (hs : ‖u z b.2‖ + ‖Ad (W z b.1 b.2) (u z (b.2 + unit _ b.1))‖ < 1 / 10 ∧
      a * ‖twistField a (W z) (u z) b.1 b.2‖ + a * ‖A z b.1 b.2‖ < 1 / 10) :
    AnalyticAt ℂ (fun t ↦ twistedFirst a (W t) (u t) (A t) b.1 b.2) z := by
  have h : (1:ℝ)/10 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  exact analyticAt_movedForm (A := fun t ↦ twistField a (W t) (u t)) (𝔄 := A) ha
    (analyticAt_twistField_of_analyticAt (V := W) (lam := u) (hu _) (hu _) hW
      (hs.1.trans h)) hA (hs.2.trans h)

/-- The third form is holomorphic on the interior bonds. -/
theorem analyticAt_twistedSecond_p [NeZero n] (a : ℝ) (U : Config N n) (hb : b ∈ innerBondsIn X)
    (hu : ∀ x, AnalyticAt ℂ (fun t ↦ u t x) z)
    (hJ : AnalyticAt ℂ (fun t ↦ J t b.1 b.2) z)
    (hK : ∀ x μ ν, plaqCorners x μ ν ⊆ X → AnalyticAt ℂ (fun t ↦ (F t).K μ ν x) z)
    (hψ : ∀ x ∈ X, AnalyticAt ℂ (fun t ↦ (F t).ψ x) z) :
    AnalyticAt ℂ (fun t ↦ (twistedSecond a U (u t) (J t) (F t)).p b.1 b.2) z := by
  have hAd (x : Site n) {Z : ℂ → Matrix (Fin N) (Fin N) ℂ} (h : AnalyticAt ℂ Z z) :
      AnalyticAt ℂ (fun t ↦ Ad (zoneTransition (u t) x) (Z t)) z :=
    SFBounds.Ad_analyticAt (W := fun t ↦ zoneTransition (u t) x)
      ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp ((hu x).fun_const_smul (c := Complex.I))) h
  have hB := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
  simp only [twistedSecond, AdF0, Ds2, D0, Dfw]
  refine ((hAd _ hJ).fun_sub (Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_)).fun_sub
    (((SFBounds.Ad_analyticAt (W := fun _ ↦ U b.1 b.2) analyticAt_const
      (hAd _ (hψ _ hB.2))).fun_sub (hAd _ (hψ _ hB.1))).fun_const_smul)
  split_ifs with hν
  · obtain ⟨h₁,h₂⟩ := mem_innerBondsIn.1 hb ν hν
    exact ((SFBounds.Ad_analyticAt (W := fun _ ↦ U.val ⟨b.2,ν,false⟩)
      analyticAt_const (hAd _ (hK _ _ _ h₂))).fun_sub (hAd _ (hK _ _ _ h₁))).fun_const_smul
  · exact analyticAt_const

end Family

variable {W : Config N n} {A J : Form1 N n} {F : SecondEntryForms N n} {u : Form0 N n}

/-- The first form is real when the outer pair and the logarithm are real. -/
theorem twistedFirst_mem_lie [NeZero N] (hG : G.LieInput) (ha : 0 < a)
    (hW : W b.1 b.2 ∈ G.carrier) (hA : A b.1 b.2 ∈ G.lie) (hu : ∀ x, u x ∈ G.lie)
    (hs : ‖u b.2‖ + ‖Ad (W b.1 b.2) (u (b.2 + unit _ b.1))‖ < 1 / 10 ∧
      a * ‖twistField a W u b.1 b.2‖ + a * ‖A b.1 b.2‖ < 1 / 10) :
    twistedFirst a W u A b.1 b.2 ∈ G.lie := by
  exact movedForm_mem_lie (A := twistField a W u) (𝔄 := A) hG ha
    (twistField_mem_lie hG hW (hu _) (hu _) hs.1) hA hs.2

/-- Reality of the remainder in the second entry. -/
theorem twistedSecond_p_mem_lie [NeZero n] (hG : G.LieInput) (a : ℝ)
    (hU : ∀ μ x, U μ x ∈ G.carrier) (hb : b ∈ innerBondsIn X)
    (hu : ∀ x, u x ∈ G.lie) (hJ : J b.1 b.2 ∈ G.lie)
    (hK : ∀ x μ ν, plaqCorners x μ ν ⊆ X → F.K μ ν x ∈ G.lie)
    (hψ : ∀ x ∈ X, F.ψ x ∈ G.lie) :
    (twistedSecond a U u J F).p b.1 b.2 ∈ G.lie := by
  have hAd (x : Site n) {Z : Matrix (Fin N) (Fin N) ℂ} (h : Z ∈ G.lie) :
      Ad (zoneTransition u x) Z ∈ G.lie := G.Ad_mem_lie (GaugeGroup.expU_I_smul_mem (hu x)) h
  have hi {Z : Matrix (Fin N) (Fin N) ℂ} (h : Z ∈ G.lie) : (a : ℂ)⁻¹ • Z ∈ G.lie := by
    rw [← Complex.ofReal_inv]
    exact G.smul_mem_lie h _
  have hB := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
  simp only [twistedSecond, AdF0, Ds2, D0, Dfw]
  refine hG.sub_mem (hG.sub_mem (hAd _ hJ) (hG.sum_mem _ fun ν _ ↦ ?_))
    (hi (hG.sub_mem (G.Ad_mem_lie (hU _ _) (hAd _ (hψ _ hB.2))) (hAd _ (hψ _ hB.1))))
  split_ifs with hν
  · obtain ⟨h₁,h₂⟩ := mem_innerBondsIn.1 hb ν hν
    exact hi (hG.sub_mem (G.Ad_mem_lie (WalkFamilies.val_mem_G G hU ⟨b.2,ν,false⟩)
      (hAd _ (hK _ _ _ h₂))) (hAd _ (hK _ _ _ h₁)))
  · exact G.zero_mem_lie

/-- At a bond away from the transition the gauge and the first form are unchanged. -/
theorem twistedFirst_zero_near [NeZero N] (ha : 0 < a) (h₀ : u b.2 = 0)
    (h₁ : u (b.2 + unit _ b.1) = 0) (hs : a * ‖A b.1 b.2‖ ≤ 1 / 32) :
    W.gauge (zoneTransition u) b.1 b.2 = W b.1 b.2 ∧
    twistedFirst a W u A b.1 b.2 = A b.1 b.2 := by
  constructor
  · simp [Config.gauge, zoneTransition, h₀, h₁]
  · have h : ‖(a : ℂ) • A b.1 b.2‖ < 1 / 4 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact hs.trans_lt (by norm_num)
    rw [twistedFirst, movedForm_apply, twistField_eq_zero h₀ h₁, smul_zero, psi_zero_left h,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.2 ha.ne')]

/-- On a star with zero logarithm the original third form is recovered. -/
theorem twistedSecond_zero_near (h₀ : u b.2 = 0) (h₁ : u (b.2 + unit _ b.1) = 0)
    (hm : ∀ ν, ν ≠ b.1 → u (b.2 - unit _ ν) = 0)
    (hJ : J b.1 b.2 = Ds2 (a : ℂ) U F.K b.1 b.2 + D0 (a : ℂ) U F.ψ b.1 b.2 + F.p b.1 b.2) :
    (twistedSecond a U u J F).p b.1 b.2 = F.p b.1 b.2 := by
  have hD : Ds2 (a : ℂ) U (twistedSecond a U u J F).K b.1 b.2 =
      Ds2 (a : ℂ) U F.K b.1 b.2 := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    split_ifs with hν
    · simp [Dbw, twistedSecond, zoneTransition, h₀, hm ν hν, Ad]
    · rfl
  have hψ : D0 (a : ℂ) U (twistedSecond a U u J F).ψ b.1 b.2 = D0 (a : ℂ) U F.ψ b.1 b.2 := by
    simp [D0, Dfw, twistedSecond, AdF0, zoneTransition, h₀, h₁, Ad]
  change Ad (zoneTransition u b.2) (J b.1 b.2) -
    Ds2 _ U (twistedSecond a U u J F).K b.1 b.2 -
    D0 _ U (twistedSecond a U u J F).ψ b.1 b.2 = _
  rw [hD, hψ, hJ]
  simp only [zoneTransition, h₀, smul_zero, expU_zero, Ad, Units.val_one, inv_one, one_mul, mul_one]
  abel

end CoreLean.WilsonLoop
