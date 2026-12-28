module

public import CoreLean.LCM6
public import CoreLean.DT1
public import CoreLean.BGA5
public import CoreLean.RegMem5

@[expose] public section

/-! # `lem:background-terms`: the background in the spaces of the old terms

BALABAN_CORE.tex, `lem:background-terms` (l. 11293): with `C_ot ≔ 2max{1, L³B'₂}`, `α^b ≔ B₃ε₁` and
`α^* ≔ ½C_otα^b`, if `20L⁴Mα^b ≤ c'₅` and `α^*` is small, then for `j ≤ k` and `X ⊂ Ω_j` the restriction of
`(U_{n+1}, J(U_{n+1}))` to `X`, with `A' = 0`, is a representative of `𝔘^c_j(X; α₀, α₁)` for all `α₀ ≥ α^*`, `α₁ > 0`
and `B_r ≥ 1`. The proof is the core's: the plaquettes and the current of `U` on `X ⊂ Ω_j` are bounded at the index `j`
by the regularity with `α^b ≤ α^*`; the gauges of the condition (i) of `def:pair-space` on the boxes are those of
`prop:landau-variants` at `L³α^b` (`regular_box_gauge`, the extended box lying in `Ω_{j−1}`), of the size
`B'₂(s/a_j)L³α^b ≤ (s/a_j)B_rα^*`; and `lem:critical-membership` gives the membership with the constants
`(α^*, α₁, α^*)`, whence with `(α₀, α₁, α₀)` by monotonicity.

Lean form: `prop:landau-variants` for boxes is the box theorem `RetainedBoxGaugeTheorem hG L m₁ R₁` with
`LR₁M₁ ≤ M`, `M₁ ≤ M` (as in `regular_membership`); "`α^* ≤ c₂` and `2α^*` is a constant `ε₁` of
`thm:background-field` on the supports `Z ⊂ X`" are the smallness conditions of `critical_membership` (`α^* ≤ c`,
`L²α^* ≤ c`, `L²B₃·2α^* ≤ c`, `C'_d·2α^* ≤ a'^v_1`, `2α^* ≤ a^v_1`); the hypothesis `X ∈ 𝐃_j` and `j ≥ 1` are not used.
The background `U_{n+1}` enters through its properties: values in `G`, regular on the support of the step with `α^b` and with `a^v_0`, critical.
* `SupportNear.ext`, `background_terms`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The points within `ra_j` of `X ⊂ Ω_j`, `j ≥ 1`, lie in the support**, for `Lr ≤ M`. -/
theorem SupportNear.ext {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportNear S W) {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ S.Ω j) {r : ℕ}
    (hr : S.L * r ≤ S.L ^ S.mM) : fineSet S (extSet S X ((r : ℕ) * sp S.L S.k j)) ⊆ W := by
  intro x hx
  have hd : ((r : ℕ) : ℝ) * sp S.L S.k j ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j - 1) := by
    have e : sp S.L S.k j = S.L * sp S.L S.k (j - 1) := by
      simp only [sp]
      rw [show j = j - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
      ring
    rw [e, ← mul_assoc, mul_comm ((r : ℕ) : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (Lattices.sp_pos (k := S.k) S.Lpos (j - 1)).le
  by_cases hj : j = 1
  · subst hj
    obtain ⟨v, hv, hvx⟩ := hx
    exact hW x v (hX hv) (hvx.trans (hd.trans
      (mul_le_mul_of_nonneg_left (Lattices.SeqDom.sp_mono S (Nat.zero_le 1)) (Nat.cast_nonneg _))))
  · have h := extSet_subset_Omega S hjk hX hd hx
    refine hW x (S.ef x) (S.Ω_anti (show 1 ≤ j - 1 by omega) h) ?_
    rw [dist_self]
    exact (gridSide_pos S S.mM 1).le

/-- **`lem:background-terms`** (see the module documentation). -/
theorem background_terms_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁)
    (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ B₂ c : ℝ, 0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.Good →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 * S.L ≤ S.R * S.L ^ S.mM →
      m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportNear S W →
    ∀ (U : Config N (SequenceAverages.N0 S)), RegularOn S hG W U Q.P.aV0 → CriticalField S hG U →
    ∀ αb : ℝ, 0 < αb → RegularOn S hG W U αb →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * αb ≤ c₅ →
      max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ c → (S.L : ℝ) ^ 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ c →
      (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb))) ≤ c →
      Q.P.C_d' * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb)) ≤ Q.P.aV1' →
      2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ Q.P.aV1 →
    ∀ (j : ℕ), 1 ≤ j → j ≤ S.k → ∀ (X : Set (Tor (ellT S.L S.mT))), X ⊆ S.Ω j →
    ∀ α₀ α₁ : ℝ, max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ α₀ → 0 < α₁ →
      PairSpaceRep Q j X α₀ α₁ α₀ (restrictPair S X U (current (aC S) hG U))
        (restrictSupport S (fineSet S X) U) 0 := by
  classical
  obtain ⟨c₅, B₂, hc₅, hB₂, hBG⟩ := regular_box_gauge hG R₀.three_le_L R₀.L_odd hSize hBox
  obtain ⟨c, hc, hCM⟩ := critical_membership_rep G hG hGc hconn (hS R₀) (by have := SequenceAverages.L_eq R₀; have := R₀.three_le_L; omega)
  refine ⟨c₅, B₂, c, hc₅, hB₂, hc, ?_⟩
  intro S Q hSL hP hM hϱ hRMS hm₁ hRM W hWn U hRegV hCrit αb hαb hReg h20 hαc hαLc hαBc hadm haV1 j hj1 hjk X
    hXj α₀ α₁ hα₀ hα₁
  set αs := max 1 ((S.L : ℝ) ^ 3 * B₂) * αb with hαs
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hmax1 : (1 : ℝ) ≤ max 1 ((S.L : ℝ) ^ 3 * B₂) := le_max_left _ _
  have hbαs : αb ≤ αs := by nlinarith only [hmax1, hαb]
  have hαs0 : 0 < αs := hαb.trans_le hbαs
  have hSh : hS S = hS R₀ := by
    have h1 := SequenceAverages.L_eq S; have h2 := SequenceAverages.L_eq R₀; omega
  have hcol : SupportCollar S W := hWn.collar (by
    have h1 : 1 ≤ S.L ^ Q.mc := Nat.one_le_pow _ _ S.Lpos
    have h2 : 2 * (27 + S.L) * 1 ≤ 2 * (27 + S.L) * S.L ^ Q.mc := Nat.mul_le_mul_left _ h1
    omega)
  obtain ⟨hPlL, hJL⟩ := layer_of_support hcol hReg.2 hj1 hjk
  -- the plaquettes and the current on `X ⊂ Ω_j`
  have hPl : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ αs * (a0 S / sp S.L S.k j) ^ 2 := fun μ ν x _ hP =>
    (hPlL μ ν x ⟨hXj hP.1, hXj hP.2.1, hXj hP.2.2.1, hXj hP.2.2.2⟩).trans
      (mul_le_mul_of_nonneg_right hbαs (sq_nonneg _))
  have hJ : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k j ^ 3 * ‖current (aC S) hG U μ x‖ ≤ αs := by
    intro μ x hx
    have h := hJL μ x (hXj hx.1) (hXj hx.2)
    have hp : 0 < sp S.L S.k j ^ 3 := by positivity
    rw [le_div_iff₀ hp] at h
    nlinarith only [h, hbαs]
  -- the gauges on the boxes
  have hBoxes : ∀ B : CoverGridBox, PairBox S X j B →
      BoxGauge (G := G) S (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U)) j B
        (boxSide S j B / sp S.L S.k j * Q.Br * αs) := by
    intro B hB
    have hside := boxSide_bounds S hB
    have hgs : gridSide S (S.L ^ S.mM) j = (S.L : ℝ) ^ S.mM * sp S.L S.k j := by
      simp only [gridSide]; push_cast; ring
    have hs0 : 0 ≤ boxSide S j B / sp S.L S.k j :=
      div_nonneg (by linarith only [hside.1, gridSide_pos S S.mM j]) hspj.le
    have hs20 : boxSide S j B / sp S.L S.k j ≤ 20 * S.L * (S.L : ℝ) ^ S.mM := by
      rw [div_le_iff₀ hspj, mul_assoc, ← hgs]; exact hside.2
    have hL3t : 0 ≤ (S.L : ℝ) ^ 3 * αb := by positivity
    have hbud : boxSide S j B / sp S.L S.k j * ((S.L : ℝ) ^ 3 * αb) ≤ c₅ := by
      refine (mul_le_mul_of_nonneg_right hs20 hL3t).trans ?_
      refine le_of_eq_of_le ?_ h20
      ring
    have hgauge := hBG S hSL hm₁ hRM hjk hXj U hαb.le (fun μ x _ _ => hReg.1 μ x)
      (retainedBaseFieldBounds_subset (hWn.ext hj1 hjk hXj hRM) hReg.2) B hB hbud
    have hK : B₂ * (boxSide S j B / sp S.L S.k j) * ((S.L : ℝ) ^ 3 * αb) ≤
        boxSide S j B / sp S.L S.k j * Q.Br * αs := by
      have hmax2 : (S.L : ℝ) ^ 3 * B₂ ≤ max 1 ((S.L : ℝ) ^ 3 * B₂) := le_max_right _ _
      have h1 : (S.L : ℝ) ^ 3 * B₂ * αb ≤ αs := by
        rw [hαs]; exact mul_le_mul_of_nonneg_right hmax2 hαb.le
      have h2 : αs ≤ Q.Br * αs := by have := Q.one_le_Br; nlinarith only [this, hαs0]
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hs0
      nlinarith only [h3]
    refine boxGauge_of_sub S (subset_refl _) (fun μ x hx hx' => ?_) (fun _ h => h) (fun _ h => h)
      (BoxGauge.mono hgauge hK)
    exact support_config_value_on S _ U μ _ (box_bond_mem S hB hx hx')
  -- `lem:critical-membership` with `α^*`, and the monotonicity
  have hmem := (hCM S (hSh) Q hP hM hϱ hRMS hcol U hRegV hCrit j hjk X hXj
    (fun _ hx => hcol.mem hj1 (hXj hx)) αs hαs0 hαc hαLc hαBc hadm haV1 hPl hBoxes
    hJ).2 α₁ hα₁
  exact hmem.mono hα₀ le_rfl hα₀

/-- **`lem:background-terms`** (see the module documentation). -/
theorem background_terms (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁)
    (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ B₂ c : ℝ, 0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.Good →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 * S.L ≤ S.R * S.L ^ S.mM →
      m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportNear S W →
    ∀ (U : Config N (SequenceAverages.N0 S)), RegularOn S hG W U Q.P.aV0 → CriticalField S hG U →
    ∀ αb : ℝ, 0 < αb → RegularOn S hG W U αb →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * αb ≤ c₅ →
      max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ c → (S.L : ℝ) ^ 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ c →
      (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb))) ≤ c →
      Q.P.C_d' * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb)) ≤ Q.P.aV1' →
      2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ Q.P.aV1 →
    ∀ (j : ℕ), 1 ≤ j → j ≤ S.k → ∀ (X : Set (Tor (ellT S.L S.mT))), X ⊆ S.Ω j →
    ∀ α₀ α₁ : ℝ, max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ α₀ → 0 < α₁ →
      restrictPair S X U (current (aC S) hG U) ∈ pairSpace₂ Q j X α₀ α₁ := by
  obtain ⟨c₅, B₂, c, hc₅, hB₂, hc, hrep⟩ := background_terms_rep G hG hGc hconn R₀ hSize hBox
  refine ⟨c₅, B₂, c, hc₅, hB₂, hc, fun S Q hSL hP hM hϱ hRMS hm₁ hRM W hWn U hRegV hCrit αb hαb hReg h20 hαc hαLc
    hαBc hadm haV1 j hj1 hjk X hXj α₀ α₁ hα₀ hα₁ => ⟨_, _, hrep S Q hSL hP hM hϱ hRMS hm₁ hRM hWn U hRegV hCrit αb hαb hReg h20
      hαc hαLc hαBc hadm haV1 j hj1 hjk X hXj α₀ α₁ hα₀ hα₁⟩⟩

end RetainedSmallField
end CoreLean

end
