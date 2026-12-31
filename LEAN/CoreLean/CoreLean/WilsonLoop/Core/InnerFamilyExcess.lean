module

public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.GluedFamilyRegular
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.SegmentAnalytic
public import CoreLean.WilsonLoop.Core.TreatedCoupling

/-!
# The inner excess over the centre of the third link

Core `prop:third-pair`(v), (vi) and `prop:membership-chain`(c).
The comparison bounds the difference of the currents itself. It can therefore be
put in the last form of the second entry. The other two forms stay fixed.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}
  {T X : Finset (Site S.size)} {U : Config N S.size} {t s : Site S.size → ℝ} {β : ℝ}

/-- The excess of the first identity of `eq:third-inside` over its own real centre.
Only the forward bonds at sites of `X` and the backward neighbours of interior bonds
enter the bounds. -/
theorem DomainSeq.IsCurrentMove.isExcessOn_inner {H : Form1 N S.size}
    {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {c₁ : Config N S.size}
    (h : D.IsCurrentMove hG T U t H k c₁) (hU : IsGField G U) (hGc : G.carrier ≤ G.complexified)
    (hXT : ∀ x ∈ X, ∀ μ, (μ, x) ∈ bondsIn T)
    (ht : ∀ x ∈ X, t x ≤ 1 / 4) (hs : ∀ x ∈ X, t x ≤ s x)
    (hs' : ∀ b ∈ innerBondsIn X, ∀ ν ≠ b.1, t (b.2 - unit _ ν) ≤ s b.2) :
    D.IsExcessOn hG X β U U U (fun x ↦ 2 * s x) H (moveEntryForms S hG H U 0 U) ∧
    EqOnBondsIn T c₁ ((expMul (S.spacing 0 : ℂ) H U).gauge k) := by
  have hsub : X ⊆ T := fun x hx ↦ (mem_bondsIn.1 (hXT x hx 0)).1
  have heq : EqOnBondsIn T c₁ ((expMul (S.spacing 0 : ℂ) H U).gauge k) := by
    intro b hb
    rw [h.eq_gauge_moveC b hb, Config.gauge, Config.gauge, moveC, Pi.smul_apply,
      Pi.smul_apply, expMul, mul_smul]
  have hV (b) (_ : b ∈ bondsIn X) : expMul (S.spacing 0 : ℂ) H U b.1 b.2 ∈ G.complexified := by
    refine mul_mem ?_ (hGc (hU _ _))
    rw [mul_smul]
    exact expU_mem_complexified hG ((G.lieCSubmodule hG).smul_mem _ (h.mem_lieC _ _))
  have hu (x) (hx : x ∈ X) := (h.bound_nonneg (hsub hx)).trans (hs x hx)
  have hk (x) : k x ∈ G.lieCStabilizer :=
    G.complexified_le_lieCStabilizer hG (h.gauge_mem_complexified x)
  unfold moveEntryForms
  rw [expMul_zero_left]
  refine ⟨⟨fun b _ ↦ h.mem_lieC _ _, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_, rfl⟩, heq⟩
  · refine (unitNorm_le_add (D.spacingAt_pos x).le (hu x hx) (hu x hx)
      (fun μ ↦ ?_) (fun i ↦ (h.gradient_le i.1 i.2 x (hXT x hx i.1)).trans (hs x hx))).trans_eq
        (two_mul _).symm
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ H μ x) μ)
      (D.spacingAt_pos x).le).trans (((le_add_of_nonneg_right (norm_nonneg _)).trans
        (h.size_le x (hsub hx))).trans (hs x hx))
  · exact SecondEntryForms.isFormOf_ofP (fun b hb ↦ (G.lieCSubmodule hG).sub_mem
      (current_mem_lieC_of_mem_bondsIn _ hG hV hb)
      (current_mem_lieC_of_mem_bondsIn _ hG (fun b _ ↦ hGc (hU _ _)) hb)) fun _ _ ↦ rfl
  · refine SecondEntryForms.isOfSizeOn_ofP (mul_nonneg (by norm_num) (hu x hx)) ?_
    intro b hb hbx
    obtain rfl := Finset.mem_singleton.1 hbx
    have hbT := innerBondsIn_mono hsub hb
    have hj := h.norm_current_sub_le (W₂ := U) (u := fun _ ↦ 1) (M := 1)
      (fun _ _ ↦ by simp [Config.gauge]) (fun _ _ ↦ one_mem _) zero_le_one
      (fun _ ↦ by simp [Ad_one]) hbT (hs _ hx) (hs' b hb) (ht _ hx)
    rw [mul_one, mul_one, current_congr_of_eqOnBondsIn _ hG heq hbT,
      current_gauge_of_mem_lieCStabilizer _ hG _ hk, AdF1, ← Ad_mul, inv_mul_cancel, Ad_one] at hj
    exact hj

/-- The excess and the forms used on the inner domain of `ZoneSetup`, including their
values at real arguments. The real forms of the centre are constant in the parameter. -/
theorem DomainSeq.innerFamilyExcess {H : ℂ → Form1 N S.size}
    {k : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {c₁ : ℂ → Config N S.size}
    (hU : IsGField G U) (hGc : G.carrier ≤ G.complexified)
    (hXT : ∀ x ∈ X, ∀ μ, (μ, x) ∈ bondsIn T)
    (ht : ∀ x ∈ X, t x ≤ 1 / 4) (hs : ∀ x ∈ X, t x ≤ s x)
    (hs' : ∀ b ∈ innerBondsIn X, ∀ ν ≠ b.1, t (b.2 - unit _ ν) ≤ s b.2)
    (hm : ∀ v ∈ Set.Icc (-1 : ℝ) 1, D.IsCurrentMove hG T U t
      (H (v * Complex.I)) (k (v * Complex.I)) (c₁ (v * Complex.I)))
    (ha : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z ↦ H z μ x) (v * Complex.I))
    (hr : ∀ᶠ u : ℝ in 𝓝 0, ∀ μ x, H u μ x ∈ G.lie)
    {F₀ : SecondEntryForms N S.size} (hF₀ : F₀.offDiag.IsRealOn G X) :
    let F := fun z ↦ moveEntryForms S hG (H z) U 0 U
    (∀ v ∈ Set.Icc (-1 : ℝ) 1,
      D.IsExcessOn hG X β U U U (fun x ↦ 2 * s x) (H (v * Complex.I)) (F (v * Complex.I)) ∧
      EqOnBondsIn T (c₁ (v * Complex.I))
        ((expMul (S.spacing 0 : ℂ) (H (v * Complex.I)) U).gauge (k (v * Complex.I))) ∧
      SecondEntryForms.IsAnalyticOn X F (v * Complex.I) ∧
      SecondEntryForms.IsAnalyticOn X (fun z ↦ (F₀ + F z).offDiag) (v * Complex.I)) ∧
    ∀ᶠ u : ℝ in 𝓝 0, (F u).IsRealOn G X ∧ (F₀ + F u).offDiag.IsRealOn G X := by
  intro F
  have hoff (z) : (F₀ + F z).offDiag = F₀.offDiag + F z := by
    refine SecondEntryForms.ext ?_ rfl rfl
    funext μ ν x
    by_cases h : μ = ν
    · subst ν
      simp [F, moveEntryForms]
    · simp only [SecondEntryForms.offDiag_K_of_ne _ h, SecondEntryForms.add_K, Pi.add_apply]
  have hbase : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier := fun _ _ ↦ hU _ _
  constructor
  · intro v hv
    obtain ⟨he, heq⟩ := (hm v hv).isExcessOn_inner (β := β) hU hGc hXT ht hs hs'
    have hF : SecondEntryForms.IsAnalyticOn X F (v * Complex.I) :=
      SecondEntryForms.isAnalyticOn_moveEntryForms hG (fun b _ ↦ ha v hv b.1 b.2)
        (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_const)
    refine ⟨he, heq, hF, ?_⟩
    simp only [hoff]
    exact SecondEntryForms.IsAnalyticOn.add
      ⟨fun _ _ _ _ ↦ analyticAt_const, fun _ _ ↦ analyticAt_const, fun _ _ ↦ analyticAt_const⟩ hF
  · filter_upwards [hr] with u hu
    have hF : (F u).IsRealOn G X := SecondEntryForms.isRealOn_moveEntryForms hG
      (fun _ _ ↦ hu _ _) hbase (fun _ _ ↦ G.zero_mem_lie) hbase
    rw [hoff]
    exact ⟨hF, hF₀.add hG hF⟩

/-- In the layer estimate of `prop:third-pair`(v), a backward neighbour on a star
can cost one layer. This costs at most a factor of `L^16` in the excess of the family. -/
theorem DomainSeq.innerFamilyExcess_decay [NeZero R] {h : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 4) {H : ℂ → Form1 N S.size}
    {k : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {c₁ : ℂ → Config N S.size}
    (hU : IsGField G U) (hGc : G.carrier ≤ G.complexified)
    (hXT : ∀ x ∈ X, ∀ μ, (μ, x) ∈ bondsIn T)
    (hm : ∀ v ∈ Set.Icc (-1 : ℝ) 1, D.IsCurrentMove hG T U
      (fun x ↦ b * oldLayerDecay S.L h (D.toDomSeq.sc x))
      (H (v * Complex.I)) (k (v * Complex.I)) (c₁ (v * Complex.I)))
    (ha : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z ↦ H z μ x) (v * Complex.I))
    (hr : ∀ᶠ u : ℝ in 𝓝 0, ∀ μ x, H u μ x ∈ G.lie)
    {F₀ : SecondEntryForms N S.size} (hF₀ : F₀.offDiag.IsRealOn G X) :
    let F := fun z ↦ moveEntryForms S hG (H z) U 0 U
    (∀ v ∈ Set.Icc (-1 : ℝ) 1,
      D.IsExcessOn hG X β U U U (fun x ↦ 2 * ((S.L : ℝ) ^ 16 *
        (b * oldLayerDecay S.L h (D.toDomSeq.sc x)))) (H (v * Complex.I)) (F (v * Complex.I)) ∧
      EqOnBondsIn T (c₁ (v * Complex.I))
        ((expMul (S.spacing 0 : ℂ) (H (v * Complex.I)) U).gauge (k (v * Complex.I))) ∧
      SecondEntryForms.IsAnalyticOn X F (v * Complex.I) ∧
      SecondEntryForms.IsAnalyticOn X (fun z ↦ (F₀ + F z).offDiag) (v * Complex.I)) ∧
    ∀ᶠ u : ℝ in 𝓝 0, (F u).IsRealOn G X ∧ (F₀ + F u).offDiag.IsRealOn G X := by
  have hL : 1 ≤ (S.L : ℝ) := Nat.one_le_cast.2 S.L_pos
  have ht (x : Site S.size) : b * oldLayerDecay S.L h (D.toDomSeq.sc x) ≤ 1 / 4 :=
    (mul_le_of_le_one_right hb (by
      rw [oldLayerDecay, inv_le_one₀ (by positivity)]
      exact one_le_pow₀ hL)).trans hb₁
  have hs (x y : Site S.size) (hy : D.toDomSeq.sc y ≤ D.toDomSeq.sc x + 1) :
      b * oldLayerDecay S.L h (D.toDomSeq.sc y) ≤
        (S.L : ℝ) ^ 16 * (b * oldLayerDecay S.L h (D.toDomSeq.sc x)) := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hb
    rw [oldLayerDecay, oldLayerDecay, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ hL (by omega)
  refine DomainSeq.innerFamilyExcess
    (s := fun x ↦ (S.L : ℝ) ^ 16 * (b * oldLayerDecay S.L h (D.toDomSeq.sc x)))
    hU hGc hXT (fun x _ ↦ ht x) (fun x _ ↦ hs x x (Nat.le_succ _)) ?_ hm ha hr hF₀
  intro q _ ν hν
  refine hs _ _ (D.sc_le_succ_of_mem_plaqCorners
    (p := (q.2 - unit _ ν, ν, q.1)) hν ?_ (mem_plaqCorners_self ..))
  simp [plaqCorners]

end CoreLean.WilsonLoop
