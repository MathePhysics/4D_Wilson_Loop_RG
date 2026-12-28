module

public import CoreLean.USE2
public import CoreLean.UIW3
public import CoreLean.P3V3a

@[expose] public section

/-! # `thm:unit-lattice`(v) on the torus: the proof

`unit_lattice_v_T' : UnitLatticeVStatementT' hG`. The numbers, in the order of the choices:
* `r_max` of `lem:unit-inverse-walks` (UIW3); the thresholds `c⁰_cube, c⁰_E, c⁰_Γ, a⁰_w, δ_D` of
  `lem:unit-second-entry` (USE2);
* `thm:walk-structure` with `R_W = 2` (`a_{w,1}, c_{w,1}, B_w, δ_sf`) and `lem:local-units` at `δ₁ = δ_sf/2^{15}`
  (`c_L, C_lf`), the inputs of the family of `Y`;
* `c_cube = min(c⁰_cube, c_{w,1}, c_L, 1/256)`; `lem:unit-form-walks` (UFW2) at `c_cube` and `r_M`, at
  `a_w = min(a⁰, a_{w,1}, a⁰_w)` and `δ₀ = min(δ_s, δ₁)`: `c_E^F, γ_b, θ_Γ, C_ent, c_Γ^F, C_U, δ_U`;
* `c_E = min(c_E^F, c⁰_E, c_cube)`, `c_Γ = min(c_Γ^F, c⁰_Γ, c_E)`; `lem:unit-inverse-walks` (UIW3) at these:
  `M₁, R₁, ϱ_b, C_h, c'_Γ`, and `γ_f, γ_r, θ_U, C_ΓU, C^U_inv, A_U`; `lem:unit-second-entry` at `C^U_inv, θ_U, γ_r`;
  `c'_Γ := min(c'^U_Γ, c_Γ)`;
* `m_w` above the thresholds of the lemmata and those making `M_w = L^{m_M}` large: `LargeFor δ₀` (the family of `Y`),
  `16K₁/(δ₀γ_b)` and `36A/δ₀` (the two conditions of BIW4 for `C_Y`), `8K_I/(11δ_Uγ_f)` and `4A_I/δ_U` (the two
  conditions of `lem:unit-inverse-walks`); `M⋆` the maximum of those of the lemmata;
* for `m_M`: `C_I, γ_U` of `lem:unit-second-entry`, `B = C_U + C_Iγ_U + 2C^U_inv`, `δ = min(δ_U, δ_I)`.
On each sequence: the family of `Y` (`y_family_perS`), UFW2, its family moved to `𝔔_Γ(c_E, c_Γ)`, UIW3 and its (iv),
`lem:unit-second-entry` with the family of (iv) moved to `𝔔'_Γ(c'_Γ)`, and `ulv_combine`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`thm:unit-lattice`(v)** on the torus (see the module documentation). -/
theorem unit_lattice_v_T' {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : UnitLatticeVStatementT' hG := by
  intro R₀ h28
  have hL1' : 1 < R₀.L := by omega
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast (by omega : 0 < R₀.L)
  obtain ⟨rMax, hrMax, hUIW⟩ := unit_inverse_walks_T3 hG hGc hconn R₀ h28
  refine ⟨rMax, hrMax, fun β hβ0 hβ1 rM hrM hrMmax => ?_⟩
  obtain ⟨cc₀, cE₀, cG₀, aw₀, δD, hcc₀, hcE₀, hcG₀, haw₀, hδD, hUSE⟩ :=
    unit_second_entry_T'' hG hGc hconn R₀ h28 β hβ0 hβ1
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bsf, Bw, δsf, haw₁, hcw₁, hBsf, hBsfBw, hδsf, hWS⟩ :=
    walk_structure_T G hGc hG hconn R₀ h28 β hβ0 hβ1 2 two_le_two_nat
  have hBw : 0 ≤ Bw := hBsf.le.trans hBsfBw
  obtain ⟨δ₁, hδ₁def⟩ : ∃ δ : ℝ, δ = δsf / 2 ^ 15 := ⟨_, rfl⟩
  have hδ₁ : 0 < δ₁ := by rw [hδ₁def]; positivity
  obtain ⟨m₃, e₃, mw₃, Mst₃, cL, cwL, Clf, hcL, -, hClf, hLU⟩ := local_units hG hGc hconn R₀ h28 β hβ0 hβ1 δ₁ hδ₁
  -- `c_cube`, `a_w`, `δ₀`
  obtain ⟨ccube, hccdef⟩ : ∃ c : ℝ, c = min (min cc₀ cw₁) (min cL (1 / 256)) := ⟨_, rfl⟩
  have hccube : 0 < ccube := hccdef ▸ lt_min (lt_min hcc₀ hcw₁) (lt_min hcL (by norm_num))
  have hcc1 : ccube ≤ cc₀ := hccdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hcc2 : ccube ≤ cw₁ := hccdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hcc3 : ccube ≤ cL := hccdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcc4 : ccube ≤ 1 / 256 := hccdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨a₀, ha₀, hUFWa⟩ := unit_form_walks_T2 hG hGc hconn R₀ h28 β hβ0 hβ1 ccube hccube rM hrM
  obtain ⟨aw, hawdef⟩ : ∃ a : ℝ, a = min (min a₀ aw₁) aw₀ := ⟨_, rfl⟩
  have haw : 0 < aw := hawdef ▸ lt_min (lt_min ha₀ haw₁) haw₀
  have ha1 : aw ≤ a₀ := hawdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have ha2 : aw ≤ aw₁ := hawdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have ha3 : aw ≤ aw₀ := hawdef ▸ min_le_right _ _
  obtain ⟨δs, hδs, hUFWb⟩ := hUFWa aw haw ha1
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ : ℝ, δ = min δs δ₁ := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := hδ₀def ▸ lt_min hδs hδ₁
  have hδ₀s : δ₀ ≤ δs := hδ₀def ▸ min_le_left _ _
  have hδ₀1 : δ₀ ≤ δ₁ := hδ₀def ▸ min_le_right _ _
  have hδG : δ₀ / 4 ≤ δsf / 2 ^ 17 := by
    have : δ₀ ≤ δsf / 2 ^ 15 := hδ₁def ▸ hδ₀1
    calc δ₀ / 4 ≤ δsf / 2 ^ 15 / 4 := by gcongr
      _ = δsf / 2 ^ 17 := by ring
  obtain ⟨m₀F, e₀F, mwF, MstF, cEF, γb, θΓ, Cent, cGamF, CU, δU, hcEF, hγb, hθΓ, hCent, hcGamF, hCU, hδU, hF⟩ :=
    hUFWb δ₀ hδ₀ hδ₀s
  -- `c_E`, `c_Γ`
  obtain ⟨cE, hcEdef⟩ : ∃ c : ℝ, c = min (min cEF cE₀) ccube := ⟨_, rfl⟩
  have hcE : 0 < cE := hcEdef ▸ lt_min (lt_min hcEF hcE₀) hccube
  have hcE1 : cE ≤ cEF := hcEdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hcE2 : cE ≤ cE₀ := hcEdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hcE3 : cE ≤ ccube := hcEdef ▸ min_le_right _ _
  obtain ⟨cGam, hcGdef⟩ : ∃ c : ℝ, c = min (min cGamF cG₀) cE := ⟨_, rfl⟩
  have hcGam : 0 < cGam := hcGdef ▸ lt_min (lt_min hcGamF hcG₀) hcE
  have hcG1 : cGam ≤ cGamF := hcGdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hcG2 : cGam ≤ cG₀ := hcGdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hcG3 : cGam ≤ cE := hcGdef ▸ min_le_right _ _
  -- `lem:unit-inverse-walks`
  obtain ⟨m₀I, e₀I, mwI, M₁, R₁, MstI, ϱb, Ch, cGam'U, hCh, hcG'U, hI⟩ :=
    hUIW β hβ0 hβ1 ccube hccube cE cGam CU δU aw hcE hcGam hCU hδU haw
  have hc1p : ∀ α δ : ℝ, 0 < α → 0 < δ → 0 < (R₀.toContSeq).c1 α δ := fun α δ hα hδ => c1_pos R₀ hα hδ
  have hc1n : ∀ α δ : ℝ, 0 ≤ (R₀.toContSeq).c1 α δ := fun α δ => c1_nonnegS R₀ α δ
  have hND : 0 ≤ countND (200 * R₀.L) := by unfold countND; positivity
  have hN2 : 0 ≤ countN2 R₀.L (200 * R₀.L) := by unfold countN2; positivity
  obtain ⟨γf, hγfdef⟩ : ∃ x : ℝ, x = ((120 : ℝ) * 2 ^ 17 * (R₀.L : ℝ) ^ 16)⁻¹ := ⟨_, rfl⟩
  have hγf : 0 < γf := by rw [hγfdef]; positivity
  obtain ⟨γr, hγrdef⟩ : ∃ x : ℝ, x = max (4 * Real.sqrt N * countND (200 * R₀.L) * CU *
      (R₀.toContSeq).c1 (1 / 2) (2 * δU) + 1)
      (2 * (R₀.toContSeq).c1 (1 / 2) (δU / 2) * countN2 R₀.L (200 * R₀.L) * CU) := ⟨_, rfl⟩
  have hγr1 : 1 ≤ γr := by
    rw [hγrdef]
    refine le_trans ?_ (le_max_left _ _)
    have := hc1n (1 / 2) (2 * δU)
    have : 0 ≤ 4 * Real.sqrt N * countND (200 * R₀.L) * CU * (R₀.toContSeq).c1 (1 / 2) (2 * δU) := by positivity
    linarith
  have hγr : 0 < γr := by linarith
  obtain ⟨κU, hκUdef⟩ : ∃ x : ℝ, x = Real.sqrt N * countND (200 * R₀.L) * CU + 2 * γr + 1 := ⟨_, rfl⟩
  have hκU : 0 < κU := by rw [hκUdef]; positivity
  obtain ⟨θU, hθUdef⟩ : ∃ x : ℝ, x = min (δU / 4) (γf * δU / (24 * κU * (R₀.toContSeq).c1 (1 / 2) (δU / 2))) :=
    ⟨_, rfl⟩
  have hθU : 0 < θU := by
    rw [hθUdef]
    have := hc1p (1 / 2) (δU / 2) (by norm_num) (by positivity)
    exact lt_min (by positivity) (by positivity)
  obtain ⟨CΓU, hCΓUdef⟩ : ∃ x : ℝ, x = 16 * Real.sqrt N / γf := ⟨_, rfl⟩
  have hCΓU : 0 ≤ CΓU := by rw [hCΓUdef]; positivity
  obtain ⟨CinvU, hCinvUdef⟩ : ∃ x : ℝ, x = CΓU * (1 + (R₀.toContSeq).c1 (1 / 4) (θU / 4)) := ⟨_, rfl⟩
  have hCinvU : 0 ≤ CinvU := by rw [hCinvUdef]; have := hc1n (1 / 4) (θU / 4); positivity
  obtain ⟨AU, hAUdef⟩ : ∃ x : ℝ, x = N * CU + (1 + Real.sqrt N) := ⟨_, rfl⟩
  have hAU : 0 ≤ AU := by rw [hAUdef]; positivity
  -- `lem:unit-second-entry`
  obtain ⟨m₀U, e₀U, mwU, MstU, γbU, hU⟩ := hUSE CinvU θU γr hCinvU hθU hγr
  obtain ⟨cGam', hcG'def⟩ : ∃ c : ℝ, c = min cGam'U cGam := ⟨_, rfl⟩
  have hcGam' : 0 < cGam' := hcG'def ▸ lt_min hcG'U hcGam
  have hcG'1 : cGam' ≤ cGam'U := hcG'def ▸ min_le_left _ _
  have hcG'2 : cGam' ≤ cGam := hcG'def ▸ min_le_right _ _
  -- the thresholds on `m_M`
  obtain ⟨CY, hCYdef⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 8) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 4) *
      R₀.L * countN2 R₀.L (200 * R₀.L) ^ 2 * Clf ^ 2 * (2 * Bw) := ⟨_, rfl⟩
  have hCY : 0 ≤ CY := by
    rw [hCYdef]; have := hc1n (1 / 4) (δ₀ / 8); have := hc1n (1 / 4) (δ₀ / 4); positivity
  obtain ⟨K1, hK1def⟩ : ∃ c : ℝ, c = 4 * (R₀.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N *
      ((R₀.L : ℝ) ^ 7 * (countND (200 * R₀.L) * CY))) := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by rw [hK1def]; have := hc1n (1 / 2) (δ₀ / 16 / 2); positivity
  obtain ⟨A, hAdef⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 R₀.L (200 * R₀.L) *
      (8 * (R₀.toContSeq).c1 (1 / 4) θΓ * (R₀.L : ℝ) ^ (2 : ℤ).natAbs * countN2 R₀.L (200 * R₀.L) * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (R₀.L : ℝ) ^ 2) * (Cpu R₀.L * (R₀.L : ℝ) ^ 2) * R₀.L) := ⟨_, rfl⟩
  have hA : 0 ≤ A := by
    rw [hAdef]
    have := hc1n (1 / 2) (θΓ / 4)
    have := hc1n (1 / 4) θΓ
    have hCpu : 0 ≤ Cpu R₀.L := by have := three_le_Cpu R₀.L; linarith
    positivity
  obtain ⟨KI, hKIdef⟩ : ∃ c : ℝ, c = 4 * Real.sqrt N * countND (200 * R₀.L) * CU *
      (R₀.toContSeq).c1 (1 / 2) (δU / 2) := ⟨_, rfl⟩
  have hKI : 0 ≤ KI := by rw [hKIdef]; have := hc1n (1 / 2) (δU / 2); positivity
  obtain ⟨AI, hAIdef⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 2) (θU / 4) * countN2 R₀.L (200 * R₀.L) *
      (8 * (R₀.toContSeq).c1 (1 / 4) θU * countN2 R₀.L (200 * R₀.L) * CΓU * AU * Ch * R₀.L) := ⟨_, rfl⟩
  have hAI : 0 ≤ AI := by
    rw [hAIdef]; have := hc1n (1 / 2) (θU / 4); have := hc1n (1 / 4) θU
    have : 0 ≤ Ch := by linarith
    positivity
  obtain ⟨n0, hn0⟩ := largeFor_thr R₀ hL1' hδ₀
  obtain ⟨nBs, hnBs⟩ := mM_thr R₀ hL1' (16 * K1 / (δ₀ * γb))
  obtain ⟨nBp, hnBp⟩ := mM_thr R₀ hL1' (36 * A / δ₀)
  obtain ⟨nI1, hnI1⟩ := mM_thr R₀ hL1' (8 * KI / (11 * δU * γf))
  obtain ⟨nI2, hnI2⟩ := mM_thr R₀ hL1' (4 * AI / δU)
  refine ⟨m₁ + m₃ + m₀F + m₀I + m₀U, e₁ + e₃ + e₀F + e₀I + e₀U,
    mw₁ + mw₃ + mwF + mwI + mwU + n0 + nBs + nBp + nI1 + nI2, M₁, R₁, max (max MstF MstI) (max MstU Mst₃), ϱb,
    ccube, cE, cGam, cGam', aw, γr, γb, γbU, cGam'U, hccube, hcE, hcGam, hcGam', haw, hγr, hcG'2, hcG3, hcE3,
    hcc4.trans (by norm_num), ?_⟩
  intro mM
  obtain ⟨CI, γU, hCI, hγU, hUm⟩ := hU ccube cE cGam cGam' aw hccube hcc1 hcE hcE2 hcGam hcG2 hcGam' hcG'2 haw ha3 mM
  obtain ⟨Cu, -, hLUS⟩ := hLU mM
  refine ⟨CU + CI * γU + 2 * CinvU, min δU (min δD θU / 2 ^ 24), γU, by positivity,
    lt_min hδU (by positivity), hγU, ?_⟩
  exact ulv_perS hG R₀ h28 hrM hrMmax hWS hLUS hF hI hUm hClf hBw hδ₀ hcc2 hcc3 hcc4 ha2 hδ₀1 hδG hcE1 hcE3 hcG1
    hcG3 hcG'1 hCU hδU hγb hCI hγU hγf hCinvU hγfdef hγrdef hκUdef hθUdef hCΓUdef hCinvUdef hAUdef hCYdef hK1
    hK1def hA hAdef hKI hKIdef hAI hAIdef hn0 hnBs hnBp hnI1 hnI2

end WalkFamilies
end CoreLean

end
