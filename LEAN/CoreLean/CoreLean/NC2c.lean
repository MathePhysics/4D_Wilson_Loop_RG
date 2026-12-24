module

public import CoreLean.NC2b

@[expose] public section

/-! # `lem:near-cancellation`, Step 2 (part 3): the derivative in the gauge

Proof of `lem:near-cancellation`, Step 2: "For `B''` near `B` [...] the function `T_vB''` is holomorphic, and (a) gives
`𝔚(T_vB'') = 𝔚(B'')`. Since `T_v` acts edge by edge, the derivative at `B'' = B` in the direction `ξ1_b` is
`D𝔚(B)[ξ1_b] = D𝔚(B̂)[ξ̂1_b]` [...] because `λ(x) = 0` and `λ(x + e_μ) = Y_μ = B(b)`." Along the line
`γ(t) = B + tξ1_b`: for small `t` the invariance (a) gives `𝔚(γ(t)) = 𝔚(T_vγ(t))`; `T_vγ(t)` differs from `B̂` only at
`b`, where it is `Ψ(Y_μ + tξ, −Y_μ)` (`gauge_line`), whose derivative at `0` is `ξ̂` (`xiHat_hasDerivAt`, transferred to
the functions with values in `𝔤^c`, `hasDerivAt_gc`); the chain rule at `B` and at `B̂` gives the identity
(`deriv_gauge`).
* `hasDerivAt_gc`, `Wsum_analyticAt`, `gauge_line`, `deriv_gauge`. -/

open Metric Filter NormedSpace
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments NearCancellationR

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] [DecidableEq Ed]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A derivative of a function with values in `𝔤^c` from that of its values in the matrices. -/
theorem hasDerivAt_gc {f : ℂ → gc hG} {F : ℂ → Mat} {d : Mat} (hd : d ∈ gc hG)
    (hfF : ∀ᶠ t in 𝓝 (0 : ℂ), ((f t : gc hG) : Mat) = F t) (hF : HasDerivAt F d 0) :
    HasDerivAt f (⟨d, hd⟩ : gc hG) 0 := by
  rw [hasDerivAt_iff_isLittleO] at hF ⊢
  have h0 : ((f 0 : gc hG) : Mat) = F 0 := hfF.self_of_nhds
  refine Asymptotics.isLittleO_norm_left.1 ((Asymptotics.isLittleO_norm_left.2 hF).congr' ?_ EventuallyEq.rfl)
  filter_upwards [hfF] with t ht
  show _ = ‖((f t - f 0 - (t - 0) • (⟨d, hd⟩ : gc hG) : gc hG) : Mat)‖
  simp only [AddSubgroupClass.coe_sub, Submodule.coe_smul, ht, h0]

variable (Γ : NCGraph q R Ed)

/-- `𝔚` is holomorphic on the polydisc `‖B''‖ < 2r`. -/
theorem Wsum_analyticAt {ι : Type*} [Fintype ι] {δ r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ}
    {Φx : ι → ℝ} (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) {B'' : V hG Ed} (hB : ‖B''‖ < 2 * r) :
    AnalyticAt ℂ (Wsum Wf) B'' := by
  have h := Finset.analyticAt_sum (𝕜 := ℂ) (Finset.univ : Finset ι) (fun X _ =>
    H.anal X B'' (by rw [Metric.mem_ball, dist_zero_right]; exact hB))
  convert h using 1
  funext B'''
  simp only [Wsum, Finset.sum_apply]

open Classical in
/-- The value of the gauge map at an edge, as a function of the value of `B''` there. -/
def gaugeVal (lam : P → gc hG) (c : Ed) (y : gc hG) : gc hG :=
  if h : GaugeSmall (lam (Γ.src c) : Mat) y (lam (Γ.tgt c)) then
    ⟨psi (psi (lam (Γ.src c)) y) (-(lam (Γ.tgt c) : Mat)),
      (gauge_value_mem hG (lam (Γ.src c)).2 y.2 (lam (Γ.tgt c)).2 h).1⟩
  else y

omit [Fintype Ed] [DecidableEq Ed] in
theorem gaugeMap_eq_val (lam : P → gc hG) (B'' : V hG Ed) (c : Ed) :
    gaugeMap Γ lam B'' c = gaugeVal Γ lam c (B'' c) := rfl

omit [Fintype Ed] [DecidableEq Ed] in
/-- `T_vB''(c)` depends on `B''(c)` only. -/
theorem gaugeMap_congr (lam : P → gc hG) {B₁ B₂ : V hG Ed} {c : Ed} (h : B₁ c = B₂ c) :
    gaugeMap Γ lam B₁ c = gaugeMap Γ lam B₂ c := by
  rw [gaugeMap_eq_val, gaugeMap_eq_val, h]

omit [Fintype Ed] in
/-- The gauge of the line `B + tξ1_b`: `B̂` except at `b`, where it is `Ψ(Y_μ + tξ, −Y_μ)`. -/
theorem gauge_line (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (hha : 0 ≤ h * α)
    (hsmall : 2 ^ 12 * R * (h * α) ≤ 1) {x : Z4} (hx : lpt x ∈ cube q R) (b0 : BondQ q R) (hb0 : b0.1.1 = x)
    (ξ : gc hG) {t : ℂ} (ht : ‖t‖ * ‖(ξ : Mat)‖ ≤ 1 / 128) (c : Ed) :
    ((gaugeMap Γ (lamB Γ B x) (B + t • (Pi.single (Γ.bond b0) ξ : V hG Ed)) c : gc hG) : Mat) =
      if c = Γ.bond b0 then psi ((B (Γ.bond b0) : Mat) + t • (ξ : Mat)) (-(B (Γ.bond b0) : Mat))
      else ((gaugeMap Γ (lamB Γ B x) B c : gc hG) : Mat) := by
  have hS := (hatB_norm Γ hR hB hha hsmall hx c).1
  have hRha : 0 ≤ R * (h * α) := mul_nonneg (by linarith only [hR]) hha
  split_ifs with hc
  · subst hc
    have hY := data_norm_le Γ hB hha (Γ.bond b0)
    have hval : ((B + t • (Pi.single (Γ.bond b0) ξ : V hG Ed)) (Γ.bond b0) : Mat) = (B (Γ.bond b0) : Mat) + t • (ξ : Mat) := by
      simp
    have hS' : GaugeSmall (lamB Γ B x (Γ.src (Γ.bond b0)) : Mat) ((B + t • (Pi.single (Γ.bond b0) ξ : V hG Ed)) (Γ.bond b0))
        (lamB Γ B x (Γ.tgt (Γ.bond b0))) := by
      refine ⟨hS.1, ?_, hS.2.2⟩
      rw [hval]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      nlinarith only [hY, ht, hsmall, hRha, hha, hR]
    rw [gaugeMap_coe Γ _ _ _ hS', hval, Γ.src_bond, Γ.tgt_bond, hb0, lamB_x]
    have hY' : (B (Γ.bond b0) : Mat) = Bz Γ B x b0.1.2 := by
      classical
      have hin : InCube q (4 * R) (x, b0.1.2) := by rw [← hb0]; exact b0.2
      have hb' : (⟨(x, b0.1.2), hin⟩ : BondQ q R) = b0 := Subtype.ext (Prod.ext hb0.symm rfl)
      unfold Bz; rw [dite_eq_left_of_eq_true (eq_true hin), hb']
    rw [lamB_xe, ← hY']
    have hn : ‖(B (Γ.bond b0) : Mat) + t • (ξ : Mat)‖ < 1 / 4 := by
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_smul]
      nlinarith only [hY, ht, hsmall, hRha, hha, hR]
    simp only [Submodule.coe_zero, psi_zero_left hn]
  · have hval : (B + t • (Pi.single (Γ.bond b0) ξ : V hG Ed)) c = B c := by simp [Pi.single_eq_of_ne hc]
    rw [gaugeMap_congr Γ _ hval]

/-- **`D𝔚(B)[ξ1_b] = D𝔚(B̂)[ξ̂1_b]`** (see the module documentation). -/
theorem deriv_gauge {ι : Type*} [Fintype ι] {δ r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ}
    {Φx : ι → ℝ} (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) (hR : 2 ≤ R) (hr : 0 < r) (hr1 : r ≤ 1) {h α β : ℝ}
    {B : V hG Ed} (hB : DataBounds Γ h α β B) (hha : 0 ≤ h * α) (hsmall : 2 ^ 12 * R * (h * α) ≤ r) {x : Z4}
    (hx : lpt x ∈ cube q R) (b0 : BondQ q R) (hb0 : b0.1.1 = x) (ξ : gc hG) :
    fderiv ℂ (Wsum Wf) B (Pi.single (Γ.bond b0) ξ) =
      fderiv ℂ (Wsum Wf) (gaugeMap Γ (lamB Γ B x) B)
        (Pi.single (Γ.bond b0) ⟨xiHat (B (Γ.bond b0)) ξ, (GaugeGroup.mem_lieCSubmodule hG).2 (xiHat_mem hG
          ((GaugeGroup.mem_lieCSubmodule hG).1 (B (Γ.bond b0)).2) ((GaugeGroup.mem_lieCSubmodule hG).1 ξ.2)
          ((data_norm_le Γ hB hha _).trans (by
            have hRha : 0 ≤ R * (h * α) := mul_nonneg (by linarith only [hR]) hha
            nlinarith only [hsmall, hr1, hR, hha, hRha])))⟩) := by
  have hRha : 0 ≤ R * (h * α) := mul_nonneg (by linarith only [hR]) hha
  have hs1 : 2 ^ 12 * R * (h * α) ≤ 1 := hsmall.trans hr1
  have hha_r : h * α ≤ r / 8192 := by nlinarith only [hsmall, hR, hha, hRha]
  have hY := data_norm_le Γ hB hha (Γ.bond b0)
  have hY64 : ‖(B (Γ.bond b0) : Mat)‖ ≤ 1 / 64 := hY.trans (by nlinarith only [hha_r, hr1])
  -- the norms of the data and of the gauged data
  have hBn : ‖B‖ ≤ h * α := (pi_norm_le_iff_of_nonneg hha).2 fun c => data_norm_le Γ hB hha c
  have hBh : ‖gaugeMap Γ (lamB Γ B x) B‖ ≤ 256 * R * (h * α) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => (hatB_norm Γ hR hB hha hs1 hx c).2
  -- the line and its gauge
  set e := Γ.bond b0 with he
  set γ : ℂ → V hG Ed := fun t => B + t • (Pi.single e ξ : V hG Ed) with hγ
  have hγd : HasDerivAt γ (Pi.single e ξ) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single e ξ : V hG Ed)).const_add B
    rw [one_smul] at this
    exact this
  have hγ0 : γ 0 = B := by simp [hγ]
  -- for small `t` the gauge does not change `𝔚`
  have hsm : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ * ‖(ξ : Mat)‖ ≤ min (1 / 128) (r / 64) := by
    have hc : Continuous fun t : ℂ => ‖t‖ * ‖(ξ : Mat)‖ := continuous_norm.mul continuous_const
    exact (hc.tendsto 0).eventually (ge_mem_nhds (by simp; positivity))
  have hinv : (fun t => Wsum Wf (γ t)) =ᶠ[𝓝 0] fun t => Wsum Wf (gaugeMap Γ (lamB Γ B x) (γ t)) := by
    filter_upwards [hsm] with t ht
    have ht1 : ‖t‖ * ‖(ξ : Mat)‖ ≤ 1 / 128 := ht.trans (min_le_left _ _)
    have ht2 : ‖t‖ * ‖(ξ : Mat)‖ ≤ r / 64 := ht.trans (min_le_right _ _)
    have hlam : ∀ w ∈ cube q (8 * R), ‖lamB Γ B x w‖ ≤ r / 32 := fun w hw => by
      have := lamB_norm Γ hR hB hx hw
      show ‖((lamB Γ B x w : gc hG) : Mat)‖ ≤ r / 32
      linarith only [this, hsmall, hRha]
    have hγn : ‖γ t‖ ≤ r / 32 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      have h1 : ‖(Pi.single e ξ : V hG Ed)‖ ≤ ‖ξ‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro c
        by_cases hc : c = e
        · subst hc; simp
        · simp [Pi.single_eq_of_ne hc]
      have h2 : ‖t‖ * ‖(Pi.single e ξ : V hG Ed)‖ ≤ ‖t‖ * ‖(ξ : Mat)‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      nlinarith only [hBn, h2, ht2, hha_r, hr]
    refine (H.inv (lamB Γ B x) (γ t) (fun c => ⟨hlam _ (Γ.inside c).1, hlam _ (Γ.inside c).2⟩) hγn
      (gaugeMap Γ (lamB Γ B x) (γ t)) fun c => ?_).symm
    refine gaugeMap_eq_Tv Γ _ _ c ?_
    have hS := (hatB_norm Γ hR hB hha hs1 hx c).1
    refine ⟨hS.1, ?_, hS.2.2⟩
    have hcoe : ((γ t c : gc hG) : Mat) = (B c : Mat) + ((t • (Pi.single e ξ : V hG Ed)) c : Mat) := rfl
    rw [hcoe]
    have hc1 : ‖((t • (Pi.single e ξ : V hG Ed)) c : Mat)‖ ≤ ‖t‖ * ‖(ξ : Mat)‖ := by
      by_cases hc : c = e
      · subst hc; simp [norm_smul]
      · simp [Pi.single_eq_of_ne hc]; positivity
    have hb := data_norm_le Γ hB hha c
    refine (norm_add_le _ _).trans ?_
    nlinarith only [hb, hc1, ht1, hha_r, hr1]
  -- the derivative of the gauged line
  have hgd : HasDerivAt (fun t => gaugeMap Γ (lamB Γ B x) (γ t))
      (Pi.single e ⟨xiHat (B e) ξ, (GaugeGroup.mem_lieCSubmodule hG).2 (xiHat_mem hG
        ((GaugeGroup.mem_lieCSubmodule hG).1 (B e).2) ((GaugeGroup.mem_lieCSubmodule hG).1 ξ.2) hY64)⟩) 0 := by
    rw [hasDerivAt_pi]
    intro c
    by_cases hc : c = e
    · subst hc
      simp only [Pi.single_eq_same]
      refine hasDerivAt_gc _ ?_ (xiHat_hasDerivAt hY64 ξ)
      filter_upwards [hsm] with t ht
      rw [gauge_line Γ hR hB hha hs1 hx b0 hb0 ξ (ht.trans (min_le_left _ _))]
      exact ite_eq_left he
    · simp only [Pi.single_eq_of_ne hc]
      have hconst : (fun t => gaugeMap Γ (lamB Γ B x) (γ t) c) = fun _ => gaugeMap Γ (lamB Γ B x) B c := by
        funext t
        have hval : γ t c = B c := by simp [hγ, Pi.single_eq_of_ne hc]
        exact gaugeMap_congr Γ _ hval
      rw [hconst]
      exact hasDerivAt_const _ _
  -- the chain rule at `B` and at `B̂`
  have hW1 := (Wsum_analyticAt Γ H (lt_of_le_of_lt hBn (by nlinarith only [hha_r, hr]))).differentiableAt
  have hW2 := (Wsum_analyticAt Γ H (lt_of_le_of_lt hBh (by nlinarith only [hsmall, hRha, hr]))).differentiableAt
  have hW1' : DifferentiableAt ℂ (Wsum Wf) (γ 0) := by rw [hγ0]; exact hW1
  have hd1 := hW1'.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hγd
  have hW2' : DifferentiableAt ℂ (Wsum Wf) (gaugeMap Γ (lamB Γ B x) (γ 0)) := by rw [hγ0]; exact hW2
  have hd2 := hW2'.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hgd
  have h1 := hd1.deriv
  have h2 := hd2.deriv
  rw [hγ0] at h1 h2
  rw [← h1, ← h2]
  exact hinv.deriv_eq

end RetainedNear
end CoreLean

end
