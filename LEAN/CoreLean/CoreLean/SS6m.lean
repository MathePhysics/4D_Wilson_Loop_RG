module

public import CoreLean.SS6j
public import CoreLean.SS6k
public import CoreLean.SS6l

@[expose] public section

/-! # `prop:space-stability`(ii), SS6m: the change of the derived configuration along a disc

Proof of (ii), "The lemma of Schwarz": "`|P(1) − P(0)| ≤ (2C_stε₁/R)(a₀/a_m)²` [...] The same argument with the operator
norm in the place of `|·|` gives `a_m³‖I(1) − I(0)‖ ≤ ½λ_mα₀`." For a gauge field `U_b` with plaquettes at most
`c₀(a₀/a_l)²` on `Z` (a union of cubes of `π^{M_c}_{j'}`) and a family `τ ↦ H_τ`, holomorphic on the disc `|τ| < R`,
`R > 1`, with `a_l‖H_τ‖ ≤ c₁` on the bonds of `Z`, let `W_τ` be the derived configuration of the order `l` on `Z` of
`e^{ia₀H_τ}U_b`. On the bonds of `Z` it is `U(B_τ)` of one chart (SS6j), whose base has an orbit with the constant
`β = 2B₃L²c₀` (SS6k); `‖B_τ‖ ≤ KLc₁`, so `ρ = C_mmKLc₁` bounds `C_mm‖B_τ‖`, and the crude bound (SS6i) holds on the
disc. The plaquettes and the currents on `Z^{∼−2}` read the bonds of `Z` only (`SmallPlaquettes.plaq_congr`,
`interior_of_tildeNeg_two`, `six_of_interior`, `current_local`), so the lemma of Schwarz (SS6l) gives
`|W₁(∂p) − id| ≤ |W₀(∂p) − id| + 2√N·2√N(β + 10ρ)(a₀/a_l)²/R` and
`a_l³‖J(W₁)(b)‖ ≤ a_l³‖J(W₀)(b)‖ + 2·2(β + ρ + 512N(2ρ(ρ + β) + ρ³))/R` (`union_disc_bound`).
* `crude_plaq_mono`, `crude_current_mono`, `union_disc_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The crude bound of the plaquettes grows with `‖B‖`. -/
theorem crude_plaq_mono {β t ρ q : ℝ} (hq : 0 ≤ q) (htρ : t ≤ ρ) :
    2 * Real.sqrt N * ((β + 10 * t) * q) ≤ 2 * Real.sqrt N * ((β + 10 * ρ) * q) := by
  have h1 : (β + 10 * t) * q ≤ (β + 10 * ρ) * q := mul_le_mul_of_nonneg_right (by linarith only [htρ]) hq
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The crude bound of the current grows with `‖B‖`. -/
theorem crude_current_mono {β t ρ : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) (htρ : t ≤ ρ) :
    2 * (β + t + 512 * N * (2 * t * (t + β) + t ^ 3)) ≤ 2 * (β + ρ + 512 * N * (2 * ρ * (ρ + β) + ρ ^ 3)) := by
  have hρ : 0 ≤ ρ := ht.trans htρ
  have h1 : 2 * t * (t + β) ≤ 2 * ρ * (ρ + β) :=
    mul_le_mul (by linarith only [htρ]) (by linarith only [htρ]) (by linarith only [ht, hβ]) (by linarith only [hρ])
  have h2 : t ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ ht htρ 3
  have hN : (0 : ℝ) ≤ 512 * N := by positivity
  have h3 : 512 * N * (2 * t * (t + β) + t ^ 3) ≤ 512 * N * (2 * ρ * (ρ + β) + ρ ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hN
  linarith only [h3, htρ]

/-- **The change of the derived configuration along a holomorphic disc** (see the module documentation). -/
theorem union_disc_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c K r C : ℝ, 0 < c ∧ 0 ≤ K ∧ 0 < r ∧ 0 < C ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (l : ℕ), 1 ≤ l → ∀ (hl : l ≤ S.k) (j' : ℕ), 1 ≤ j' → Q.mc + j' ≤ S.mT + S.k →
    ∀ (Z : Set (Tor (ellT S.L S.mT))), IsCubeUnion S (gridSide S (S.L ^ Q.mc) j') Z →
    ∀ (Ub : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub → ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ c → (S.L : ℝ) * c₁ ≤ c → 2 * ((S.L : ℝ) ^ 2 * c₀) ≤ Q.P.aV1 →
      Real.sqrt N * (Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * c₀))) ≤ 1 / 512 →
      Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * c₀)) ≤ 1 / (48 * Real.sqrt N) →
      (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * c₀))) ≤ 2 * r →
      Q.P.Cmm * (K * ((S.L : ℝ) * c₁)) ≤ 1 / 512 → Q.P.Cmm * (K * ((S.L : ℝ) * c₁)) ≤ 1 / (48 * Real.sqrt N) →
      (S.L : ℝ) * (Q.P.Cmm * (K * ((S.L : ℝ) * c₁))) ≤ r / 2 →
      C * ((S.L : ℝ) * (Q.P.Cmm * (K * ((S.L : ℝ) * c₁)))) ≤ 1 / 8 →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
        hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2) →
    ∀ (R : ℝ), 1 < R → ∀ H : ℂ → Form1 N (SequenceAverages.N0 S),
      (∀ τ : ℂ, ‖τ‖ < R → AnalyticAt ℂ H τ) →
      (∀ τ : ℂ, ‖τ‖ < R → ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
        H τ μ x ∈ G.lieC ∧ sp S.L S.k l * ‖H τ μ x‖ ≤ c₁) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) (l - 1)) 2 Z) μ ν x →
        hs ((plaq (derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • H 1)))
          μ ν x : Mat) - 1) ≤
        hs ((plaq (derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • H 0)))
          μ ν x : Mat) - 1) +
          2 * (Real.sqrt N * (2 * Real.sqrt N * ((Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * c₀)) +
            10 * (Q.P.Cmm * (K * ((S.L : ℝ) * c₁)))) * (a0 S / sp S.L S.k l) ^ 2))) / R) ∧
      (∀ μ x, x ∈ bondsOf (S.ef ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) (l - 1)) 2 Z) μ →
        sp S.L S.k l ^ 3 * ‖current (aC S) hG (derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub
          (AverageHolo.moveC Ub (aC S • H 1))) μ x‖ ≤
        sp S.L S.k l ^ 3 * ‖current (aC S) hG (derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub
          (AverageHolo.moveC Ub (aC S • H 0))) μ x‖ +
          2 * (2 * (Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * c₀)) + Q.P.Cmm * (K * ((S.L : ℝ) * c₁)) +
            512 * N * (2 * (Q.P.Cmm * (K * ((S.L : ℝ) * c₁))) *
              (Q.P.Cmm * (K * ((S.L : ℝ) * c₁)) + Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * c₀))) +
              (Q.P.Cmm * (K * ((S.L : ℝ) * c₁))) ^ 3))) / R) := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c, K, hc, hK, hDC⟩ := union_disc_chart G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cR, hcR, hBO⟩ := union_base_orbit G hG hGc R₀ P₀ hP₀
  obtain ⟨r, C, hr, hC, hCr⟩ := union_moved_crude G hGc hconn (hS R₀) hh
  refine ⟨min c cR, K, r, C, lt_min hc hcR, hK, hr, hC, ?_⟩
  intro S Q hSL hSame hϱ hM l hl1 hl j' hj' hj'k Z hZ Ub hUb c₀ c₁ hc₀ hc₁ hc₀c hc₁c haV hsm hhs hβr hρs hm0s
    hρr hρC hPl R hR1 H hH hHb
  have hR : 0 < R := by linarith only [hR1]
  obtain ⟨d, hd, hτ⟩ := hDC S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub hUb c₀ c₁ hc₀ hc₁
    (hc₀c.trans (min_le_left _ _)) (hc₁c.trans (min_le_left _ _)) hPl R hR H hH hHb
  have hOrb := hBO S Q hSL hSame hϱ hM l hl j' hj' hj'k Z hZ Ub c₀ hc₀ (hc₀c.trans (min_le_right _ _)) haV hUb hPl
  obtain ⟨hcol, hRM, hTh, -, -, -, -, -, -, -, -, -, -⟩ :=
    union_setting_facts hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl hj' hj'k hZ
  have hCmm : 0 ≤ Q.P.Cmm := Q.P.B₆_nonneg.trans Q.P.B₆_le
  have hβ0 : 0 ≤ Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * c₀)) := by
    have hB₃ : 0 ≤ Q.P.B₃ := by
      have h := hP₀.2.2.2.2.2.1
      rw [hSame.2.2.2.2.2.1]; linarith only [h]
    positivity
  have hLc₁ : 0 < (S.L : ℝ) * c₁ := mul_pos (by exact_mod_cast S.Lpos) hc₁
  have hKε : K * ((S.L : ℝ) * c₁) < 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁) := by
    have h0 : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * c₀) := by positivity
    have h3 : K * ((S.L : ℝ) * c₁) < 2 * (K + 1) * ((S.L : ℝ) * c₁) := by nlinarith only [hK, hLc₁]
    linarith only [h0, h3]
  have hεCd : 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁) ≤
      Q.P.C_d * (2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁)) :=
    le_mul_of_one_le_left (lt_of_le_of_lt (mul_nonneg hK hLc₁.le) hKε).le Q.P.one_le_C_d
  -- the crude bound on the disc
  have hcrude := fun (τ : ℂ) (hτR : ‖τ‖ < R) =>
    have hρB : Q.P.Cmm * ‖supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (AverageHolo.moveC Ub (aC S • H τ)))‖ ≤ Q.P.Cmm * (K * ((S.L : ℝ) * c₁)) :=
      mul_le_mul_of_nonneg_left (hτ τ hτR).1 hCmm
    hCr (hG := hG) S Q hM hl1 hl d hOrb hTh hcol hRM hβ0 hsm hhs hβr _
      (by rw [hd]; exact lt_of_lt_of_le (lt_of_le_of_lt (hτ τ hτR).1 hKε) hεCd) (hτ τ hτR).2.1
      (hρB.trans hρs) (hρB.trans hm0s)
      ((mul_le_mul_of_nonneg_left hρB (by positivity)).trans hρr)
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρB (by positivity)) hC.le).trans hρC)
  have h0R : ‖(0 : ℂ)‖ < R := by rw [norm_zero]; exact hR
  have h1R : ‖(1 : ℂ)‖ < R := by rw [norm_one]; exact hR1
  -- the sets `Z^{∼−2} ⊂ Z^{∼−1} ⊂ Z`
  have hmM : 1 ≤ S.mM := by
    by_contra h0
    have h00 : S.mM = 0 := by omega
    rw [h00, pow_zero] at hM
    have : 0 < S.L ^ Q.mc := pow_pos S.Lpos _
    nlinarith
  have hsM := gridSide_pos S S.mM (l - 1)
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + (l - 1))) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := l - 1) (by have := S.mM_le; omega)
  have hsub : ∀ y : Site (SequenceAverages.N0 S),
      S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) (l - 1)) 2 Z → y ∈ fineSet S Z := fun y hy =>
    tildeNeg_subset S hsM hM0 hp Z (tilde_tildeNeg_two S hsM hM0 hp Z (Or.inl hy))
  refine ⟨fun μ ν x hμν hx => ?_, fun μ x hx => ?_⟩
  · -- the plaquettes
    obtain ⟨k0, k1, k2, k3⟩ : PlaqIn (fineSet S Z) μ ν x :=
      ⟨hsub _ hx.1, hsub _ hx.2.1, hsub _ hx.2.2.1, hsub _ hx.2.2.2⟩
    have hν3 : x + unit _ ν + unit _ μ ∈ fineSet S Z := by rwa [add_right_comm]
    have hpe : ∀ τ : ℂ, ‖τ‖ < R →
        plaq (derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub (AverageHolo.moveC Ub (aC S • H τ))) μ ν x =
          plaq (d.moved (supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
            (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
              (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
            (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
              (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
              (AverageHolo.moveC Ub (aC S • H τ))))) μ ν x := fun τ hτR => by
      have hE := (hτ τ hτR).2.2.2
      exact SmallPlaquettes.plaq_congr _ _ μ ν x (hE μ x ⟨k0, k1⟩) (hE ν _ ⟨k1, k3⟩) (hE μ _ ⟨k2, hν3⟩)
        (hE ν x ⟨k0, k2⟩)
    have hS := schwarz_hs (fun τ : ℂ => (plaq (d.moved (supportDeviation hG
        (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (AverageHolo.moveC Ub (aC S • H τ))))) μ ν x : Mat) - 1) hR1
      (fun τ hτR => (plaq_family_analyticAt _ (hτ τ hτR).2.2.1 μ ν x).sub analyticAt_const)
      (fun τ hτR => ((hcrude τ hτR).1 μ ν x hμν hx).trans
        (crude_plaq_mono (sq_nonneg _) (mul_le_mul_of_nonneg_left (hτ τ hτR).1 hCmm)))
    rw [hpe 1 h1R, hpe 0 h0R]
    have htri := hs_add_le ((plaq (d.moved (supportDeviation hG
        (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (AverageHolo.moveC Ub (aC S • H 0))))) μ ν x : Mat) - 1)
      (((plaq (d.moved (supportDeviation hG
        (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (AverageHolo.moveC Ub (aC S • H 1))))) μ ν x : Mat) - 1) -
        ((plaq (d.moved (supportDeviation hG
        (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (AverageHolo.moveC Ub (aC S • H 0))))) μ ν x : Mat) - 1))
    rw [add_sub_cancel] at htri
    beta_reduce at hS
    linarith only [htri, hS]
  · -- the current
    have hint := interior_of_tildeNeg_two S (n := l - 1) (by omega) hmM Z μ x hx
    have hce : ∀ τ : ℂ, ‖τ‖ < R →
        current (aC S) hG (derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z Ub
          (AverageHolo.moveC Ub (aC S • H τ))) μ x =
          current (aC S) hG (d.moved (supportDeviation hG (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
            (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
              (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
            (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
              (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
              (AverageHolo.moveC Ub (aC S • H τ))))) μ x := fun τ hτR =>
      SupportCont.current_local (aC S) hG _ _ μ x (six_of_interior (hτ τ hτR).2.2.2 hint)
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos l
    have hsp3 : 0 < sp S.L S.k l ^ 3 := by positivity
    have hS := schwarz_diff (fun τ : ℂ => current (aC S) hG (d.moved (supportDeviation hG
        (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (AverageHolo.moveC Ub (aC S • H τ))))) μ x) hR1
      (fun τ hτR => current_family_analyticAt (aC S) hG _ (hτ τ hτR).2.2.1 μ x)
      (b := 2 * (Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * c₀)) + Q.P.Cmm * (K * ((S.L : ℝ) * c₁)) +
            512 * N * (2 * (Q.P.Cmm * (K * ((S.L : ℝ) * c₁))) *
              (Q.P.Cmm * (K * ((S.L : ℝ) * c₁)) + Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * c₀))) +
              (Q.P.Cmm * (K * ((S.L : ℝ) * c₁))) ^ 3)) / sp S.L S.k l ^ 3)
      (fun τ hτR => by
        rw [le_div_iff₀ hsp3, mul_comm]
        exact ((hcrude τ hτR).2 μ x hx).trans (crude_current_mono hβ0 (mul_nonneg hCmm (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hτ τ hτR).1 hCmm)))
    rw [hce 1 h1R, hce 0 h0R]
    have htri := norm_sub_norm_le (current (aC S) hG (d.moved (supportDeviation hG
        (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (AverageHolo.moveC Ub (aC S • H 1))))) μ x)
      (current (aC S) hG (d.moved (supportDeviation hG
        (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Z) Q.P Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z) Ub)
        (restrictSupport (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Z) ⁻¹' Z)
          (AverageHolo.moveC Ub (aC S • H 0))))) μ x)
    beta_reduce at hS
    have h3 := mul_le_mul_of_nonneg_left (htri.trans hS) hsp3.le
    have e : ∀ s t : ℝ, s ≠ 0 → s * (2 * (t / s) / R) = 2 * t / R := fun s t hs => by field_simp
    rw [mul_sub, e _ _ hsp3.ne'] at h3
    linarith only [h3]

end RetainedSmallField
end CoreLean

end
