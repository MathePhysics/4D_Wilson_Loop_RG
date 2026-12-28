module

public import CoreLean.P3V3b
public import CoreLean.ULPJ
public import CoreLean.StepUnitRoot

@[expose] public section

/-! # The walk families of the unit lattice at a step: the constants

`unit_step`: numbers, chosen in the order of `unit_lattice_v_T'`, and for every `m_M` a constant `C_I` and a bound `γ_U`
of the coupling, such that on the walk sequence of every step the families of `UnitPieces` (`lem:unit-form-walks`(i),
`lem:unit-second-entry`(ii), (iii), `lem:unit-localised-positivity`(i)) and of `UnitRoot` (`lem:square-root-walks`) exist
on `𝔔_{ΓX}` for every set `S ⊂ 𝖻^*(𝒪)` of bonds. -/

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N]

/-- The body of `unit_localised_positivity_T`(i) (see `ULPiBody`). -/
theorem ulpi_body {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) :
    ∃ rMax : ℝ, 0 < rMax ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ ccube : ℝ, 0 < ccube →
    ∀ cE cGam CU δU aw : ℝ, 0 < cE → 0 < cGam → 0 ≤ CU → 0 < δU → 0 < aw →
    ∃ (m₀ e₀ mw M₁ R₁ : ℕ) (Mst ϱb cGam' : ℝ), 0 < cGam' ∧
      ULPiBody hG R₀ rMax β ccube cE cGam CU δU aw m₀ e₀ mw M₁ R₁ Mst ϱb cGam' := by
  obtain ⟨rMax, hr, h⟩ := unit_localised_positivity_T hG hGc hconn R₀ h28
  refine ⟨rMax, hr, fun β hβ hβ1 ccube hcc cE cGam CU δU aw h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨m₀, e₀, mw, M₁, R₁, Mst, ϱb, Ch, cGam', -, hcG', h'⟩ := h β hβ hβ1 ccube hcc cE cGam CU δU aw h1 h2 h3 h4 h5
  refine ⟨m₀, e₀, mw, M₁, R₁, Mst, ϱb, cGam', hcG', ?_⟩
  intro rM hrM hrMmax S n hSL hn hR12 hM1 hR1 hϱ h10 hΩ2 hWide mw' hmw hC T
    hM hR e m' hme heM hWS hsep ΩD hD hWD Mw hc1 Sb hSb 𝔔 𝔔' E R goodσ KΓ Sq I ω b K h𝔔 hK hind hrad hRK hπK hexpU
    hentK hlongK 𝔔X hX hX' I' ω' b' K' CIγ δI hCIγ hδI hδIθ hK' hc2 hc3 hr3 Y hY J J' hJ hJ' hIq Φ hΦ
  obtain ⟨k1, k2, k3, -⟩ := (h' rM hrM hrMmax S n hSL hn hR12 hM1 hR1 hϱ h10 hΩ2 hWide mw' hmw hC hM hR hme heM hWS
    hsep hD hc1 Sb hSb ω b K h𝔔 hK hind hrad hRK hπK hexpU hentK hlongK 𝔔X hX hX' ω' b' K' CIγ δI hCIγ hδI hδIθ hK'
    hc2 hc3 hr3).1 Y hY J J' hJ hJ' hIq Φ hΦ
  exact ⟨k1, k2, k3⟩

/-- **The walk families of the unit lattice at a step** (see the module documentation). -/
theorem unit_step {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (h28 : 28 ≤ R₀.L) :
    ∃ rMax : ℝ, 0 < rMax ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ rM : ℝ, 0 < rM → rM ≤ rMax →
    ∀ cJ : ℝ, 0 < cJ →
    ∃ (m₀ e₀ mw M₁ R₁ : ℕ) (Mst ϱb ccube cE cGam cGam' cGam'U aw γr γb γbU CU δU δI CinvU CT CL : ℝ),
      0 < ccube ∧ 0 < cE ∧ 0 < cGam ∧ 0 < cGam' ∧ 0 < aw ∧ 1 ≤ γr ∧ cGam' ≤ cGam ∧ cGam ≤ cE ∧ cE ≤ ccube ∧
      ccube ≤ 1 / 256 ∧ 0 ≤ CU ∧ 0 < δI ∧ δI ≤ δU / 2 ∧ 0 ≤ CinvU ∧ 0 ≤ CT ∧ 0 ≤ CL ∧ cGam ≤ cJ ∧
    ∀ mM : ℕ, ∃ CI γU : ℝ, 0 ≤ CI ∧ 0 < γU ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γU →
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
      S.Ω (n + 2) = ∅ → (oldSeq S n).IsWide (Set.univ : Set (Tor (ellT S.L S.mT))) →
    ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
    (walkSeq S n mw' hmw hC).mM = mM →
    ∀ (hM : 12 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM)
      (hR : 12 * (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R) {e m' : ℕ}
      (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw' hmw hC).mM),
      WalkSetting R₀ m₀ e₀ mw Mst (walkSeq S n mw' hmw hC) e m' →
      27 * ((20 + 2 * (200 * R₀.L)) * (walkSeq S n mw' hmw hC).L) ≤ (walkSeq S n mw' hmw hC).R →
    ∀ {ΩD : Set (Tor (ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw' hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
    IsLocalDomains G (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam (200 * R₀.L) n cGam' γ β) ∧
    ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
      UnitPieces hG hD hme heM (200 * R₀.L) (50 * R₀.L) (two_le_200L R₀) (by omega) ccube cE cGam cGam' cGam'U γ β aw rM
        γr γb γbU CU δU (CI * γ) δI CinvU ((120 : ℝ) * 2 ^ 17 * (R₀.L : ℝ) ^ 16)⁻¹ Sb ∧
      UnitRoot hG hD hme heM (200 * R₀.L) (50 * R₀.L) (two_le_200L R₀) (by omega) ccube cE cGam cGam' cGam'U γ β aw rM
        γr γb γbU δI CT CL Sb := by
  have hL1' : 1 < R₀.L := by omega
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast (by omega : 0 < R₀.L)
  obtain ⟨rMaxI, hrMaxI, hUIW⟩ := unit_inverse_walks_T3 hG hGc hconn R₀ h28
  obtain ⟨rMaxP, hrMaxP, hULP⟩ := ulpi_body hG hGc hconn R₀ h28
  refine ⟨min rMaxI rMaxP, lt_min hrMaxI hrMaxP, fun β hβ0 hβ1 rM hrM hrMmax' cJ hcJ => ?_⟩
  have hrMmax : rM ≤ rMaxI := hrMmax'.trans (min_le_left _ _)
  have hrMP : rM ≤ rMaxP := hrMmax'.trans (min_le_right _ _)
  obtain ⟨cc₀, cE₀, cG₀, aw₀, δD, hcc₀, hcE₀, hcG₀, haw₀, hδD, hUSE⟩ :=
    unit_second_entry_T'' hG hGc hconn R₀ h28 β hβ0 hβ1
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bsf, Bw, δsf, haw₁, hcw₁, hBsf, hBsfBw, hδsf, hWS₁⟩ :=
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
  obtain ⟨cGam, hcGdef⟩ : ∃ c : ℝ, c = min (min cGamF (min cG₀ cJ)) cE := ⟨_, rfl⟩
  have hcGam : 0 < cGam := hcGdef ▸ lt_min (lt_min hcGamF (lt_min hcG₀ hcJ)) hcE
  have hcG1 : cGam ≤ cGamF := hcGdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hcG2 : cGam ≤ cG₀ := hcGdef ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcGJ : cGam ≤ cJ := hcGdef ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcG3 : cGam ≤ cE := hcGdef ▸ min_le_right _ _
  -- `lem:unit-inverse-walks`
  obtain ⟨m₀I, e₀I, mwI, M₁, R₁, MstI, ϱb, Ch, cGam'U, hCh, hcG'U, hI⟩ :=
    hUIW β hβ0 hβ1 ccube hccube cE cGam CU δU aw hcE hcGam hCU hδU haw
  obtain ⟨m₀P, e₀P, mwP, M₁P, R₁P, MstP, ϱbP, cGam'P, hcG'P0, hP⟩ :=
    hULP β hβ0 hβ1 ccube hccube cE cGam CU δU aw hcE hcGam hCU hδU haw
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
  obtain ⟨cGam', hcG'def⟩ : ∃ c : ℝ, c = min (min cGam'U cGam'P) cGam := ⟨_, rfl⟩
  have hcGam' : 0 < cGam' := hcG'def ▸ lt_min (lt_min hcG'U hcG'P0) hcGam
  have hcG'1 : cGam' ≤ cGam'U := hcG'def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hcG'P : cGam' ≤ cGam'P := hcG'def ▸ (min_le_left _ _).trans (min_le_right _ _)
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
  obtain ⟨δI, hδIdef⟩ : ∃ x : ℝ, x = min δD θU / 2 ^ 24 := ⟨_, rfl⟩
  have hδI : 0 < δI := by rw [hδIdef]; have := lt_min hδD hθU; positivity
  have hDθ : δI ≤ θU := by
    rw [hδIdef]
    exact (div_le_self (lt_min hδD hθU).le (by norm_num)).trans (min_le_right _ _)
  have hIU : δI ≤ δU / 2 := by
    have : θU ≤ δU / 4 := hθUdef ▸ min_le_left _ _
    linarith only [this, hDθ, hδU]
  obtain ⟨nI0, hnI0⟩ := largeFor_thr R₀ hL1' hδI
  obtain ⟨nP, hnP⟩ := mM_thr R₀ hL1' (96 * Real.sqrt N * countND (200 * R₀.L) ^ 2 *
      (Cpu R₀.L * (R₀.L : ℝ) ^ 2 * R₀.L) ^ 2 * CU * (R₀.toContSeq).c1 (1 / 2) (δU / 2) / (γf * δU ^ 2))
  refine ⟨m₁ + m₃ + m₀F + m₀I + m₀U + m₀P, e₁ + e₃ + e₀F + e₀I + e₀U + e₀P,
    mw₁ + mw₃ + mwF + mwI + mwU + n0 + nBs + nBp + nI1 + nI2 + nI0 + nP + mwP, M₁ + M₁P, R₁ + R₁P,
    max (max (max MstF MstI) (max MstU Mst₃)) MstP, max ϱb ϱbP,
    ccube, cE, cGam, cGam', cGam'U, aw, γr, γb, γbU, CU, δU, δI, CinvU,
    4 / Real.pi * γr ^ (1 / 2 : ℝ) * CinvU + 2 / Real.pi * γr ^ (-(1 / 2 : ℝ)) * ((1 + 2 * CU) * 2),
    2 * γr * CinvU + γr⁻¹ * (1 + 4 * CU), hccube, hcE, hcGam,
    hcGam', haw, hγr1, hcG'2, hcG3, hcE3, hcc4, hCU, hδI, hIU, hCinvU, by positivity, by positivity, hcGJ, ?_⟩
  intro mM
  rw [hδIdef] at hδI hDθ hnI0
  obtain ⟨CI, γU₀, hCI, hγU₀, hUm⟩ := hU ccube cE cGam cGam' aw hccube hcc1 hcE hcE2 hcGam hcG2 hcGam' hcG'2 haw ha3 mM
  obtain ⟨Cu, -, hLUS⟩ := hLU mM
  rw [← hδIdef] at hδI
  -- the conditions on the coupling
  obtain ⟨B1, hB1⟩ : ∃ x : ℝ, x = 32 * Real.sqrt N * countND (200 * R₀.L) * CI * (R₀.toContSeq).c1 (1 / 2) δI := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ x : ℝ, x = ((R₀.toContSeq).c1 (1 / 2) (δI / 4) + (R₀.toContSeq).c1 (1 / 4) (δI / 4)) *
      countN2 R₀.L (200 * R₀.L) * ((R₀.toContSeq).c1 (1 / 4) δI * countN2 R₀.L (200 * R₀.L) * CI * (1 + 2 * CU)) :=
    ⟨_, rfl⟩
  have c0 := hc1n (1 / 2) δI
  have c2 := hc1n (1 / 2) (δI / 4)
  have c3 := hc1n (1 / 4) (δI / 4)
  have c4 := hc1n (1 / 4) δI
  have hB10 : 0 ≤ B1 := by rw [hB1]; positivity
  have hB20 : 0 ≤ B2 := by rw [hB2]; positivity
  refine ⟨CI, min γU₀ (min (γf / (B1 + 1)) (1 / 2 / (B2 + 1))), hCI, by positivity, fun γ hγ hγU S n hSL hn hR12 hM1
    hR1 hϱ h10 hΩ2 hWide mw' hmw hC hTm hM hR e m' hme heM hWS hsep ΩD hD hWD => ?_⟩
  have g1 : B1 * γ ≤ γf := by
    have h := hγU.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, hγ]
  have g2 : B2 * γ ≤ 1 / 2 := by
    have h := hγU.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, hγ]
  have hR1a : 6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM := le_trans (by gcongr <;> omega) hR1
  have hR1b : 6 * S.L * R₁P * M₁P ≤ S.R * S.L ^ S.mM := le_trans (by gcongr <;> omega) hR1
  have hloc : IsLocalDomains G (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam (200 * R₀.L) n
      cGam' γ β) :=
    qGamXT_localDomains hG hcc4 (hcG'2.trans (hcG3.trans (hcE3.trans hcc4))) _ _ _ _ _
      (qGam_local G hG hcE3 (hcE3.trans hcc4) (hcG3.trans (hcE3.trans hcc4)) _)
  refine ⟨hloc, fun Sb hSb => ?_⟩
  have hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    have h2 : 12 ≤ S.L ^ mw' := hM
    have hmw1 : 1 ≤ mw' := Nat.one_le_iff_ne_zero.2 fun h0 => by
      rw [h0, pow_zero] at h2
      omega
    have h1 : S.L ^ 1 ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos (hmw1.trans hmw)
    rw [pow_one] at h1
    exact Nat.mul_le_mul (by omega) h1
  have hPc := unit_pieces_perS hG R₀ h28 hrM hrMmax hWS₁ hLUS hF hI hUm hP hrMP hClf hBw hδ₀ hcc2 hcc3 hcc4 ha2 hδ₀1 hδG
    hcE1 hcE3 hcG1 hcG3 hcG'1 hcG'P (hδIdef ▸ hδI) hDθ hCU hδU hγb hCI hγU₀ hγf hCinvU hγfdef hγrdef hκUdef hθUdef
    hCΓUdef hCinvUdef hAUdef hCYdef hK1 hK1def hA hAdef hKI hKIdef hAI hAIdef hn0 hnBs hnBp hnI0 hnP hnI1 hnI2 γ hγ
    (hγU.trans (min_le_left _ _)) (by rw [← hδIdef]; refine le_trans (le_of_eq ?_) g1; rw [hB1]; ring) S n hSL hn hR12
    hM1 hR1a hR1b hϱ h10 hΩ2 hWide mw' hmw hC hTm hM hR hme heM hWS hsep hD Sb hSb
  rw [← hδIdef, hγfdef] at hPc
  have hTL : (walkSeq S n mw' hmw hC).L = R₀.L := hWS.1
  have hRM := hWS.2.2.2.2.2.2.2.2.1
  have hCUc : 0 ≤ CI * γ := mul_nonneg hCI hγ.le
  have hX : 0 ≤ countN2 R₀.L (200 * R₀.L) * ((R₀.toContSeq).c1 (1 / 4) δI * countN2 R₀.L (200 * R₀.L) * CI *
      (1 + 2 * CU)) * γ := by positivity
  have hB2X : B2 * γ = (R₀.toContSeq).c1 (1 / 2) (δI / 4) * (countN2 R₀.L (200 * R₀.L) * ((R₀.toContSeq).c1 (1 / 4) δI *
      countN2 R₀.L (200 * R₀.L) * CI * (1 + 2 * CU)) * γ) + (R₀.toContSeq).c1 (1 / 4) (δI / 4) *
      (countN2 R₀.L (200 * R₀.L) * ((R₀.toContSeq).c1 (1 / 4) δI * countN2 R₀.L (200 * R₀.L) * CI * (1 + 2 * CU)) * γ) := by
    rw [hB2]; ring
  refine ⟨hPc, unit_root_perS hG R₀ hTL h28 hsep ?_
    (fun b hb => (stepIn_of_isWide hn hRMS Fact.out b (hSb hb).1).1) hloc hPc hCU hCUc hδI hIU hγr1 (hγrdef ▸ le_max_right _ _) ?_ ?_ ?_⟩
  · calc (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos (walkSeq S n mw' hmw hC).Lpos _)
  · refine le_trans (le_of_eq_of_le ?_ (le_add_of_nonneg_right (mul_nonneg c3 hX))) (hB2X ▸ g2)
    ring
  · refine le_trans (le_of_eq_of_le ?_ (le_add_of_nonneg_left (mul_nonneg c2 hX))) (hB2X ▸ g2)
    ring
  · have h := (hnI0 (walkSeq S n mw' hmw hC) hTL (by have := hWS.2.2.2.2.2.1; omega) hRM 2 (by norm_num)).1
    rw [r1_congrL hTL, show (2 : ℝ) ^ 2 = 4 by norm_num, ← hδIdef] at h
    exact h

end WalkFamilies
end CoreLean

end
