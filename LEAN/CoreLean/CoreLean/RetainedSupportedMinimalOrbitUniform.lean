module

public import CoreLean.RetainedSupportOrbit
public import CoreLean.RetainedSupportedCriticalRegular
public import CoreLean.RetainedSupportedCover
public import CoreLean.RetainedMinimalOrbitConstants
public import CoreLean.RetainedNearbyCriticalUniform

@[expose] public section

/-! The minimum and its full real orbit on the physical support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedAxialRepresentative
  WalkLocal MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- Comparison of the restricted Yang–Mills action in the actual supported fibre. -/
def RetainedSupportedOrbitComparisonAt (hG : G.LieInput) (S : SeqDom) (W : Set (Fine[S]))
    (V : LBond S → Matˣ) (aV0 : ℝ) : Prop :=
  ∀ U ∈ SupportedDataFibre S W V, SupportedRegularField S hG W U aV0 →
    SupportedCriticalField S hG W U →
    ∀ X ∈ SupportedDataFibre S W V, SupportedRegularField S hG W X aV0 →
      supportAction S W U ≤ supportAction S W X ∧
      (supportAction S W U = supportAction S W X →
        ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧
          X = gaugeSupportedConfig S W u U)

/-- The same supported minimiser witnesses the critical and minimal orbit
conclusions and the two covering estimates. -/
def RetainedSupportedMinimalOrbitWithCoverAt (hG : G.LieInput) (S : SeqDom) (W : Set (Torus[S]))
    (L m₁ R₂ : ℕ) (aV0 aV1 B₃ ε₁ : ℝ) (V : LBond S → Matˣ) (CInterior : ℝ → ℝ) : Prop :=
  let D := S.ef ⁻¹' W
  ∃ U : SupportedConfig S D N,
    SupportedRegularField S hG D U (B₃ * ε₁) ∧ SupportedMinimalField S hG D aV0 V U ∧
    (∀ X : SupportedConfig S D N,
      (X ∈ SupportedDataFibre S D V ∧ SupportedRegularField S hG D X aV0 ∧ SupportedCriticalField S hG D X) ↔
      ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧
        X = gaugeSupportedConfig S D u U) ∧
    (∀ X : SupportedConfig S D N, SupportedMinimalField S hG D aV0 V X → SupportedCriticalField S hG D X) ∧
    RetainedSupportedMinimalOrbitCoverAt (G := G) S W U L m₁ R₂ aV1 B₃ ε₁ CInterior

/-- The supported minimiser and its orbit with the exact improved coefficient. -/
theorem RetainedSupportedMinimalOrbitWithCoverAt.orbit (hG : G.LieInput) (S : SeqDom) (W : Set (Torus[S]))
    {L m₁ R₂ : ℕ} {aV0 aV1 B₃ ε₁ : ℝ} {V : LBond S → Matˣ} {C : ℝ → ℝ}
    (h : RetainedSupportedMinimalOrbitWithCoverAt hG S W L m₁ R₂ aV0 aV1 B₃ ε₁ V C) :
    RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' W) V aV0 (B₃ * ε₁) := by
  obtain ⟨U, hReg, hMin, hUnique, hCritical, _⟩ := h
  exact ⟨U, hReg, hMin, hUnique, hCritical⟩


/-- The common minimiser at its selected cutoff and cover constants. -/
def RetainedSupportOrbitAtCutoffs (hG : G.LieInput) (L m₁ R₂ : ℕ) (aV0 aV1 B₃ : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = L → S.mM = m₁ → R₂ ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
    ∀ (V : LBond S → Matˣ), (∀ c, V c ∈ G.carrier) →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ aV1 → SupportedRegularData S (S.ef ⁻¹' W) V ε →
      RetainedSupportedMinimalOrbitWithCoverAt hG S W L m₁ R₂ aV0 aV1 B₃ ε V InteriorSchauder.CI

/-- The selected supported orbit keeps the collar required by the
inner domain and the subsequent comparison of minimisers. -/
def RetainedSupportedOrbitSelection (hG : G.LieInput) (L m₁ R₁ : ℕ) : Prop :=
  ∃ (R₂ : ℕ) (aV0 aV1 B₃ : ℝ),
    R₁ ≤ R₂ ∧ L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 2 * B₃ * aV1 ≤ aV0 ∧
      RetainedSupportOrbitAtCutoffs hG L m₁ R₂ aV0 aV1 B₃


/-- The uniform minimal-orbit theorem on a support, with the constants
of the physical box, Landau, and nearby critical estimates. -/
def RetainedSupportedMinimalOrbitTheorem (hG : G.LieInput) (L m₁ R₁ : ℕ)
    (ρb c4 c5Box Cpf c5 a5 cb CJ B5 C3 : ℝ) (CInterior : ℝ → ℝ) : Prop :=
  let M₁ := L ^ m₁
  ∃ (R₂ : ℕ) (aV0 aV1 B₃ : ℝ), R₁ ≤ R₂ ∧ ρb ≤ ((R₂ * M₁ : ℕ) : ℝ) ∧
    0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 2 * B₃ * aV1 ≤ aV0 ∧ aV0 ≤ c4 / (L : ℝ)^2 ∧
    B₃ * aV1 ≤ cb ∧ (20 * (L : ℝ) + 3 * R₁) * M₁ * (L : ℝ)^3 * aV0 ≤ c5Box ∧
    2 * ((M₁ : ℝ) + 1) * Cpf * aV0 ≤ min c5 a5 ∧
    2 * (L : ℝ)^3 * (1 + CJ) * (1 + 10 * B5) * Cpf * aV1 ≤ aV0 ∧
    2 * (1 + 10 * B5) * Cpf * aV1 ≤ cb ∧
    1024 * (B5 + Real.sqrt N * Cpf) * Cpf * aV1 ≤ 1 ∧
    4 * (L : ℝ) * B5 * Cpf * aV1 ≤ min (c4 / 2) (2 * C3)⁻¹ ∧
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ → R₂ ≤ S.R →
      10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (W : Set Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
    ∀ (V : LBond S → Matˣ), (∀ c, V c ∈ G.carrier) →
    ∀ ε₁ : ℝ, 0 ≤ ε₁ → ε₁ ≤ aV1 → SupportedRegularData S (S.ef ⁻¹' W) V ε₁ →
    RetainedSupportedMinimalOrbitWithCoverAt hG S W L m₁ R₂ aV0 aV1 B₃ ε₁ V CInterior

omit [NeZero N] in
private theorem supported_orbit_regular_of_above (hG : G.LieInput) (S : SeqDom) (D : Set (Fine[S]))
    (U : SupportedConfig S D N) {b : ℝ} (hb : 0 ≤ b)
    (hReg : ∀ ε : ℝ, 0 < ε → b ≤ ε → SupportedRegularField S hG D U ε) :
    SupportedRegularField S hG D U b := by
  have hb' : b ≤ b + 1 := le_add_of_nonneg_right zero_le_one
  refine ⟨(hReg (b + 1) (by positivity) hb').1, fun j hj => ⟨?_, ?_⟩⟩
  · intro i k x hx
    let c := (a0 S / sp S.L S.k j)^2
    have hc : 0 < c := sq_pos_of_pos (div_pos (a0_pos S) (Lattices.sp_pos S.Lpos j))
    by_contra! hbad
    have hlt : b < hs ((plaq (supportedConfigValue S D U) i k x : Mat) - 1) / c :=
      (lt_div_iff₀ hc).2 hbad
    obtain ⟨ε, hε, hlt'⟩ := exists_between hlt
    have h := ((hReg ε (hb.trans_lt hε) hε.le).2 j hj).1 i k x hx
    exact ((lt_div_iff₀ hc).1 hlt').not_ge h
  · intro i x hx hx' hStar
    let a := sp S.L S.k j ^ 3
    have ha : 0 < a := pow_pos (Lattices.sp_pos S.Lpos j) 3
    by_contra! hbad
    have hlt : b < ‖current (a0 S : ℂ) hG (supportedConfigValue S D U) i x‖ * a := (div_lt_iff₀ ha).1 hbad
    obtain ⟨ε, hε, hlt'⟩ := exists_between hlt
    have h := ((hReg ε (hb.trans_lt hε) hε.le).2 j hj).2 i x hx hx' hStar
    exact hlt'.not_ge ((le_div_iff₀ ha).1 h)

omit [NeZero N] in
private theorem supported_orbit_data_on_iff (S : SeqDom) (W : Set (Torus[S]))
    (V : LBond S → Matˣ) (ε : ℝ) :
    RegularDataOn S W V ε ↔ SupportedRegularData S (S.ef ⁻¹' W) V ε := by
  constructor
  · intro h j i k x hp hx
    exact h j i k x hp (fun a b => by obtain ⟨y, hy, e⟩ := hx a b; exact e ▸ hy)
  · intro h j i k x hp hx
    refine h j i k x hp fun a b => ?_
    let z := dataCorner S j i k x a b
    let y := SFCov.ups (hS S) S.mT S.k j z
    have e : S.ef y = levelPoint S j z := levelPoint_ups S hp.1 z
    exact ⟨y, by change S.ef y ∈ W; exact e.symm ▸ hx a b, e⟩

private theorem supported_orbit_prefix_collar (S : SeqDom) (m₁ R₂ r m : ℕ) (hr : r ≤ R₂)
    (W : Set (Torus[S])) (hW : RetainedSupportWideCollar S m₁ R₂ W) :
    RetainedSupportWideCollar (S.truncate m) m₁ r W := by
  intro x hx y hy
  have hy₁ : y ∈ S.Ω 1 := by
    by_cases hm : 1 ≤ m
    · rwa [S.truncate_Ω_of_le hm] at hy
    · rw [S.truncate_Ω_of_lt (by omega : m < 1)] at hy
      exact hy.elim
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ R₂ by exact_mod_cast hr) (by positivity : 0 ≤ (S.L : ℝ)^m₁))
    (Lattices.sp_pos (k := S.k) S.Lpos 1).le
  exact h.trans_lt (hW x hx y hy₁)

omit [NeZero N] in
private theorem supported_orbit_data_transport {S T : SeqDom} (e : T = S)
    (W : Set (Torus[S])) (V : LBond S → Matˣ) {ε : ℝ}
    (hV : ∀ c, V c ∈ G.carrier) (hReg : RegularDataOn S W V ε) :
    let W' := cast (congrArg (fun Q : SeqDom => Set (Torus[Q])) e.symm) W
    let V' := e.symm ▸ V
    (∀ c, V' c ∈ G.carrier) ∧ RegularDataOn T W' V' ε := by
  cases e
  exact ⟨hV, hReg⟩

omit [NeZero N] in
private theorem supported_orbit_final_critical {S T : SeqDom} (e : T = S)
    (hG : G.LieInput) (W : Set (Torus[S])) (V : LBond S → Matˣ) {ε : ℝ} :
    let D := (S.ef ⁻¹' W)
    let W' := cast (congrArg (fun Q : SeqDom => Set (Torus[Q])) e.symm) W
    let D' := (T.ef ⁻¹' W')
    let V' := e.symm ▸ V
    (∃ U : SupportedConfig T D' N, U ∈ SupportedDataFibre T D' V' ∧
      SupportedRegularField T hG D' U ε ∧ SupportedCriticalField T hG D' U) →
    ∃ U : SupportedConfig S D N, U ∈ SupportedDataFibre S D V ∧
      SupportedRegularField S hG D U ε ∧ SupportedCriticalField S hG D U := by
  cases e
  exact id


/-- The common-grid assembly uses the grid and box chart of the
physical providers. -/
theorem retained_supported_minimal_orbit_of_physical_providers_on_grid_with_selection (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L m₁ R₁ : ℕ) (hL : 3 ≤ L) (hOdd : Odd L) (hm₁ : 2 ≤ m₁) (hR₁ : 21 * L ≤ R₁)
    {ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ a₄ B_H B₂ : ℝ}
    (hc₄ : 0 < c₄) (hcBox : 0 < cBox) (hCpf : 1 ≤ Cpf) (hc₅ : 0 < c₅) (ha₅ : 0 < a₅)
    (hcb : 0 < cb) (hCJ : 0 ≤ CJ) (hB₅ : 0 ≤ B₅) (hC₃ : 0 < C₃) (ha₄ : 0 < a₄)
    (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) (hRegular : RetainedSupportedCriticalRegularTheorem hG L m₁ R₁) :

    ∀ (Rmin : ℕ) (cStepRef cStepData cCompare Kstep : ℝ),
      0 < cStepRef → 0 < cStepData → 0 < cCompare → 0 ≤ Kstep →
      (∀ S : SeqDom, S.L = L → S.mM = m₁ → Rmin ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ Rmin W →
        ∀ α δ aV0 : ℝ, 0 ≤ α → α ≤ cStepRef → 0 ≤ δ → δ ≤ cStepData →
          0 < aV0 → aV0 ≤ cCompare → α ≤ aV0 → Kstep * (α + δ) ≤ aV0 →
          RetainedSupportedOrbitStep hG S (S.ef ⁻¹' W) α δ aV0) →
      (∀ S : SeqDom, S.L = L → S.mM = m₁ → Rmin ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ Rmin W →
        ∀ (V : LBond S → Matˣ), (∀ c, V c ∈ G.carrier) →
        ∀ aV0 : ℝ, 0 < aV0 → aV0 ≤ cCompare →
          RetainedSupportedOrbitComparisonAt hG S (S.ef ⁻¹' W) V aV0) →
      RetainedSupportedMinimalOrbitTheorem hG L m₁ R₁ ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃
        InteriorSchauder.CI ∧ RetainedSupportedOrbitSelection hG L m₁ R₁ := by
  have hL₀ : 0 < L := by omega
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL₀
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL₀
  obtain ⟨cEx, CB, C₁, hcEx, hCB, hC₁, hFamily⟩ := retained_support_minimal_orbit_data_family G hGc L hL
  obtain ⟨cCov, cRef, cData, hcCov, hcRef, hcData, hInduction⟩ :=
    retained_support_minimal_orbit_induction hG hGc hconn L hL
  obtain ⟨cCov', hcCov', hOrbit⟩ := retained_support_minimal_orbit_of_comparison hG hGc hconn L hL
  let M := L ^ m₁
  have hM : 0 < M := pow_pos hL₀ _
  have hBoxSize : 2 ≤ R₁ * M := by
    exact (show 2 ≤ R₁ by omega).trans (Nat.le_mul_of_pos_right _ hM)
  obtain ⟨cCover, BBox, hcCover, hBBox, hCover⟩ :=
    retained_supported_minimal_orbit_cover_clauses hG L m₁ R₁ hL hOdd hBoxSize hBox
  obtain ⟨R₃, cLC, BLC, hR₃, hcLC, hBLC, hLC⟩ := hRegular
  intro Rmin cStepRef cStepData cCompare Kstep hcStepRef hcStepData hcCompare hKstep hStep hCompare
  obtain ⟨r, hr⟩ := exists_nat_ge ρs
  let R₂ := max R₃ (max r (max Rmin (L * (20 + 5 * R₁) + 6)))
  have hR₃₂ : R₃ ≤ R₂ := le_max_left _ _
  have hR₁₂ : R₁ ≤ R₂ := hR₃.trans hR₃₂
  have hRmin : Rmin ≤ R₂ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hρ₂ : ρs ≤ ((R₂ * M : ℕ) : ℝ) := by
    have he : r ≤ R₂ * M :=
      ((le_max_left r _).trans (le_max_right R₃ _)).trans (Nat.le_mul_of_pos_right _ hM)
    exact hr.trans (by exact_mod_cast he)
  let B₃ := max BLC (2 * BBox * (L : ℝ)^3 * BLC)
  have hB₃ : 1 ≤ B₃ := hBLC.trans (le_max_left _ _)
  let cStart := min cLC (min cCov (min cCov' (min cRef (min cStepRef cCompare))))
  have hcStart : 0 < cStart := lt_min hcLC (lt_min hcCov (lt_min hcCov' (lt_min hcRef (lt_min hcStepRef hcCompare))))
  let cDatum := min cData cStepData
  have hcDatum : 0 < cDatum := lt_min hcData hcStepData
  obtain ⟨aV0, haV0, hRef⟩ := retained_minimal_orbit_reference_budget L M R₁
    (Cpf := Cpf) (B₂ := B₂) hc₄ hcBox hc₅ ha₅ hcCov hcDatum hcStart ha₄
  have haLC : aV0 ≤ cLC := hRef.improve.trans (min_le_left _ _)
  have haCov : aV0 ≤ cCov := hRef.improve.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haCov' : aV0 ≤ cCov' :=
    hRef.improve.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haRef : aV0 ≤ cRef :=
    hRef.improve.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have haRefStep : aV0 ≤ cStepRef :=
    hRef.improve.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have haCompare : aV0 ≤ cCompare :=
    hRef.improve.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨aBase, haBase, hData⟩ := retained_minimal_orbit_data_budget L N M R₂
    (B₅ := B₅) (CJ := CJ) (B_H := B_H) (B₃ := B₃) (c₁ := C₁) (cB := CB) (BLC := BLC)
    (zero_lt_one.trans_le hCpf) hcb hc₄ hC₃ ha₄ ha₅ hcDatum hcEx hcCover haV0
  have hBLC₀ : 0 ≤ BLC := zero_le_one.trans hBLC
  have hCB₀ : 0 ≤ CB := zero_le_one.trans hCB
  let A₀ := (L : ℝ)^3 * BLC * CB
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  let aStep := aV0 / (1 + Kstep * (A₀ + C₁))
  have hDenom : 0 < 1 + Kstep * (A₀ + C₁) := by positivity
  let aV1 := min aBase aStep
  have haV1 : 0 < aV1 := lt_min haBase (div_pos haV0 hDenom)
  have hBase : aV1 ≤ aBase := min_le_left _ _
  have hMove (ε : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ aV1) : Kstep * (A₀ + C₁) * ε ≤ aV0 := by
    have h := (le_div_iff₀ hDenom).1 (hε₁.trans (min_le_right aBase aStep))
    nlinarith only [h, hε]
  have hCpf₀ : 0 ≤ Cpf := zero_le_one.trans hCpf
  have hCoverBudget :
      (2 * R₂ * M : ℝ) * aV1 * ((L : ℝ)^3 * BLC) ≤ cCover := by
    have h := mul_le_mul_of_nonneg_left hBase
      (show 0 ≤ (2 * R₂ * M : ℝ) * ((L : ℝ)^3 * BLC) by positivity)
    calc
      _ = (2 * R₂ * M : ℝ) * ((L : ℝ)^3 * BLC) * aV1 := by ring
      _ ≤ (2 * R₂ * M : ℝ) * ((L : ℝ)^3 * BLC) * aBase := h
      _ = (2 * R₂ * M : ℝ) * aBase * ((L : ℝ)^3 * BLC) := by ring
      _ ≤ cCover := hData.cover
  have hField : RetainedSupportOrbitAtCutoffs hG L m₁ R₂ aV0 aV1 B₃ := by
    intro S hSL hSm hRS hWalk W hW V hV ε hε hε₁ hVReg
    have hRS₁ : 21 * S.L ≤ S.R := by rw [hSL]; exact hR₁.trans (hR₁₂.trans hRS)
    have hRM₅ : 5 * S.L ≤ S.R * S.L ^ S.mM :=
      (show 5 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
    have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM := by omega
    have hSize := nearby_level_size S (hSm.symm ▸ hm₁) hWalk
    have hWide : S.IsWide W := by
      right
      rintro x ⟨y, hy, hxy⟩
      by_contra hx
      have hPow : 1 ≤ (S.L : ℝ)^m₁ := one_le_pow₀ (by exact_mod_cast S.Lpos)
      have hR₂ : (5 : ℝ) ≤ R₂ := by
        exact_mod_cast (show 5 ≤ R₂ from (by omega : 5 ≤ R₁).trans hR₁₂)
      have hR := hR₂.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hPow)
      exact (hW x hx y hy).not_ge (hxy.trans (mul_le_mul_of_nonneg_right hR (Lattices.sp_pos S.Lpos _).le))
    have hCollar : SupportCollar S (S.ef ⁻¹' W) :=
      retained_support_test_collar S m₁ R₂ hW (by omega)
    let V' : LBond (S.truncate S.k) → Matˣ := S.truncate_full.symm ▸ V
    have hVOn := (supported_orbit_data_on_iff S W V ε).2 hVReg
    obtain ⟨hV', hVReg'⟩ := supported_orbit_data_transport S.truncate_full W V hV hVOn
    obtain ⟨F⟩ := hFamily S hSL hRM₅ W hWide V' hV' ε hε (hε₁.trans (hBase.trans hData.descent)) hVReg'
    let εOuter := CB * ε
    let α := (S.L : ℝ)^3 * (BLC * εOuter)
    let δ := C₁ * ε
    have hE : 0 ≤ εOuter := mul_nonneg hCB₀ hε
    have hδ : 0 ≤ δ := mul_nonneg hC₁.le hε
    obtain ⟨hαCap, _, _, hAsc⟩ := hData.ascent ε hε (hε₁.trans hBase)
    have hαCap' : α ≤ aV0 := by simpa only [α, εOuter, hSL] using hαCap
    have hα₀ : 0 ≤ α := by positivity
    have hDelta : δ ≤ cDatum := hAsc.data_small
    have hInitial : 6 * Real.sqrt N * εOuter ≤ aV0 := hAsc.initial
    have hBudget : Kstep * (α + δ) ≤ aV0 := by
      convert hMove ε hε hε₁ using 1
      dsimp only [α, δ, εOuter, A₀]
      rw [hSL]
      ring
    have hαGain : BLC * εOuter ≤ α :=
      le_mul_of_one_le_left (mul_nonneg hBLC₀ hE) (one_le_pow₀ (by exact_mod_cast S.Lpos))
    have hEcap : BLC * εOuter ≤ cLC := hαGain.trans (hαCap'.trans haLC)
    let D := S.ef ⁻¹' W
    have hImprove (m : ℕ) (U : SupportedConfig (S.truncate m) D N) (Z : LBond (S.truncate m) → Matˣ)
        (e : ℝ) (he : 0 ≤ e) (heE : e ≤ εOuter) (hDataZ : RegularDataOn (S.truncate m) W Z e)
        (hUF : U ∈ SupportedDataFibre (S.truncate m) D Z)
        (hR : SupportedRegularField (S.truncate m) hG D U aV0)
        (hC : SupportedCriticalField (S.truncate m) hG D U) :
        SupportedRegularField (S.truncate m) hG D U (BLC * e) := by
      have hBE := (mul_le_mul_of_nonneg_left heE hBLC₀).trans hEcap
      exact supported_orbit_regular_of_above hG (S.truncate m) D U (mul_nonneg hBLC₀ he)
        (hLC (S.truncate m) hSL hSm (hR₃₂.trans hRS) W (supported_orbit_prefix_collar S m₁ R₂ R₃ m hR₃₂ W hW)
          U Z aV0 e haV0.le haLC he hBE ((supported_orbit_data_on_iff (S.truncate m) W Z e).1 hDataZ) hUF hC hR).2
    have hSteps (m : ℕ) (_ : m ≤ S.k) :
        RetainedSupportedOrbitStep hG (S.truncate m) D α δ aV0 :=
      hStep (S.truncate m) hSL hSm (hRmin.trans hRS) hWalk W
        (supported_orbit_prefix_collar S m₁ R₂ Rmin m hRmin W hW)
        α δ aV0 hα₀ (hαCap'.trans haRefStep) hδ (hDelta.trans (min_le_right _ _)) haV0 haCompare hαCap' hBudget
    obtain ⟨U, hUF, hUC, hUR⟩ := hInduction S hSL hRM hSize W hWide V' εOuter ε C₁ BLC aV0
      hE hδ hBLC₀ hInitial haV0.le haCov (hαCap'.trans haRef) (hDelta.trans (min_le_left _ _)) F
      hSteps (fun m _ U hF hR hC he => hImprove m U (F.data m) εOuter hE le_rfl he hF hR hC) S.k le_rfl
    rw [F.terminal] at hUF
    have hεE : ε ≤ εOuter := le_mul_of_one_le_left hε hCB
    have hSmall := hImprove S.k U V' ε hε hεE hVReg' hUF
      (retained_supported_regularField_mono hG (S.truncate S.k) D U (hαGain.trans hαCap') hUR) hUC
    have hFinal : ∃ U : SupportedConfig S D N, U ∈ SupportedDataFibre S D V ∧
        SupportedRegularField S hG D U (BLC * ε) ∧ SupportedCriticalField S hG D U :=
      supported_orbit_final_critical S.truncate_full hG W V ⟨U, hUF, hSmall, hUC⟩
    have hWmin : RetainedSupportWideCollar S m₁ Rmin W := by
      intro x hx y hy
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show (Rmin : ℝ) ≤ R₂ by exact_mod_cast hRmin) (by positivity : 0 ≤ (S.L : ℝ)^m₁))
        (Lattices.sp_pos (k := S.k) S.Lpos 1).le
      exact h.trans_lt (hW x hx y hy)
    obtain ⟨U, hReg, hMin, hUnique, hCrit⟩ := hOrbit S hSL (by omega) D hCollar aV0 (BLC * ε)
      haV0.le haCov' ((mul_le_mul_of_nonneg_left hεE hBLC₀).trans (hαGain.trans hαCap')) V hFinal
      (hCompare S hSL hSm (hRmin.trans hRS) hWalk W
        hWmin V hV aV0 haV0 haCompare)
    exact ⟨U, retained_supported_regularField_mono hG S D U
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε) hReg, hMin, hUnique, hCrit,
      hCover S hSL hSm R₂ hR₁₂ W U ε BLC B₃ aV1 hε hBLC₀ (le_max_right _ _) hCoverBudget hReg⟩
  have hRGeom : L * (20 + 5 * R₁) + 6 ≤ R₂ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAllow : 2 * B₃ * aV1 ≤ aV0 :=
    (mul_le_mul_of_nonneg_left hBase (by positivity)).trans hData.allowance
  refine ⟨?_, R₂, aV0, aV1, B₃, hR₁₂, hRGeom, haV0, haV1, hB₃, hAllow, hField⟩
  exact ⟨R₂, aV0, aV1, B₃, hR₁₂, hρ₂, haV0, haV1, hB₃,
    (mul_le_mul_of_nonneg_left hBase (by positivity)).trans hData.allowance,
    (le_div_iff₀ (sq_pos_of_pos hLr)).2 (by simpa only [mul_comm] using hRef.critical),
    (mul_le_mul_of_nonneg_left hBase (by positivity)).trans hData.block, hRef.box, hRef.pair,
    (mul_le_mul_of_nonneg_left hBase (by positivity)).trans hData.support,
    (mul_le_mul_of_nonneg_left hBase (by positivity)).trans hData.support_current,
    (mul_le_mul_of_nonneg_left hBase (by positivity)).trans hData.support_plaquette,
    (mul_le_mul_of_nonneg_left hBase (by positivity)).trans hData.support_move, hField⟩

theorem retained_supported_minimal_orbit_of_physical_providers_on_grid (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L m₁ R₁ : ℕ) (hL : 3 ≤ L) (hOdd : Odd L) (hm₁ : 2 ≤ m₁) (hR₁ : 21 * L ≤ R₁)
    {ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ a₄ B_H B₂ : ℝ}
    (hc₄ : 0 < c₄) (hcBox : 0 < cBox) (hCpf : 1 ≤ Cpf) (hc₅ : 0 < c₅) (ha₅ : 0 < a₅)
    (hcb : 0 < cb) (hCJ : 0 ≤ CJ) (hB₅ : 0 ≤ B₅) (hC₃ : 0 < C₃) (ha₄ : 0 < a₄)
    (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) (hRegular : RetainedSupportedCriticalRegularTheorem hG L m₁ R₁) :

    ∀ (Rmin : ℕ) (cStepRef cStepData cCompare Kstep : ℝ),
      0 < cStepRef → 0 < cStepData → 0 < cCompare → 0 ≤ Kstep →
      (∀ S : SeqDom, S.L = L → S.mM = m₁ → Rmin ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ Rmin W →
        ∀ α δ aV0 : ℝ, 0 ≤ α → α ≤ cStepRef → 0 ≤ δ → δ ≤ cStepData →
          0 < aV0 → aV0 ≤ cCompare → α ≤ aV0 → Kstep * (α + δ) ≤ aV0 →
          RetainedSupportedOrbitStep hG S (S.ef ⁻¹' W) α δ aV0) →
      (∀ S : SeqDom, S.L = L → S.mM = m₁ → Rmin ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ Rmin W →
        ∀ (V : LBond S → Matˣ), (∀ c, V c ∈ G.carrier) →
        ∀ aV0 : ℝ, 0 < aV0 → aV0 ≤ cCompare →
          RetainedSupportedOrbitComparisonAt hG S (S.ef ⁻¹' W) V aV0) →
      RetainedSupportedMinimalOrbitTheorem hG L m₁ R₁ ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃
        InteriorSchauder.CI := by
  intro Rmin cStepRef cStepData cCompare Kstep hcStepRef hcStepData hcCompare hKstep hStep hCompare
  exact (retained_supported_minimal_orbit_of_physical_providers_on_grid_with_selection hG hGc hconn
    L m₁ R₁ hL hOdd hm₁ hR₁ (ρs := ρs) (B_H := B_H) (B₂ := B₂)
    hc₄ hcBox hCpf hc₅ ha₅ hcb hCJ hB₅ hC₃ ha₄ hBox hRegular
    Rmin cStepRef cStepData cCompare Kstep hcStepRef hcStepData hcCompare hKstep hStep hCompare).1

/-- The checked descent, ascending induction, and supported regularity
give all four minimiser clauses from the physical nearby and action providers. -/
theorem retained_supported_minimal_orbit_of_physical_providers (T : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mStart : ℕ := 0) :
    ∃ (m₁ R₁ : ℕ) (ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ : ℝ),
    mStart ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * T.L ≤ R₁ ∧
    ∀ (Rmin : ℕ) (cStepRef cStepData cCompare Kstep : ℝ),
      0 < cStepRef → 0 < cStepData → 0 < cCompare → 0 ≤ Kstep →
      (∀ S : SeqDom, S.L = T.L → S.mM = m₁ → Rmin ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ Rmin W →
        ∀ α δ aV0 : ℝ, 0 ≤ α → α ≤ cStepRef → 0 ≤ δ → δ ≤ cStepData →
          0 < aV0 → aV0 ≤ cCompare → α ≤ aV0 → Kstep * (α + δ) ≤ aV0 →
          RetainedSupportedOrbitStep hG S (S.ef ⁻¹' W) α δ aV0) →
      (∀ S : SeqDom, S.L = T.L → S.mM = m₁ → Rmin ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ Rmin W →
        ∀ (V : LBond S → Matˣ), (∀ c, V c ∈ G.carrier) →
        ∀ aV0 : ℝ, 0 < aV0 → aV0 ≤ cCompare →
          RetainedSupportedOrbitComparisonAt hG S (S.ef ⁻¹' W) V aV0) →
      RetainedSupportedMinimalOrbitTheorem hG T.L m₁ R₁ ρs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃
        InteriorSchauder.CI := by
  let L := T.L
  have hL : 3 ≤ L := T.three_le_L
  have hh : 1 ≤ hS T := by unfold hS; have := T.three_le_L; omega
  obtain ⟨mRegular, hRegular⟩ := retained_supported_critical_regular_at_least T hG hGc hconn
  let mMin := max mRegular mStart
  obtain ⟨m₁, R₁, ρs, cBox, Cpf, a₄, B_H, C₆, a₅, B₅, c₄, cb, CJ, c₅, B₂, hMinGrid, hm₁, hR₁, hρs,
    hcBox, hCpf, ha₄, hBH, hC₆, ha₅, hB₅, hc₄, hcb, hCJ, hc₅, hB₂, hBox, hLandau, hPair⟩ :=
    retained_nearby_common_charts_at_least T hG mMin hGc hconn
  obtain ⟨_, _, C, _, _, _, _, hC, _, _, _⟩ :=
    constraintRemainderRowBounds_of_level_data (N := N) (hS T) hh
  let C₃ := max 1 C
  have hC₃ : 0 < C₃ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨m₁, R₁, ρs, c₄, cBox, Cpf, c₅, a₅, cb, CJ, B₅, C₃,
    (le_max_right _ _).trans hMinGrid, hm₁, hR₁, ?_⟩
  exact retained_supported_minimal_orbit_of_physical_providers_on_grid hG hGc hconn L m₁ R₁ hL T.L_odd hm₁ hR₁
    (ρs := ρs) (B_H := B_H) (B₂ := B₂) hc₄ hcBox hCpf hc₅ ha₅ hcb hCJ hB₅ hC₃ ha₄ hBox
    (hRegular m₁ R₁ ((le_max_left _ _).trans hMinGrid))


end

end CoreLean.RetainedVariational