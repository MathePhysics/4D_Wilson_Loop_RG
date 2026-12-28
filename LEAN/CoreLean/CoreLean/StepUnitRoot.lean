module

public import CoreLean.StepUnitPieces
public import CoreLean.PresLie
public import CoreLean.PresLieInv
public import CoreLean.LGStmt

@[expose] public section

/-! # The family of `Γ_S(𝐔, 𝐉)^{-1/2}` at a step

`UnitRoot`: the family of `lem:square-root-walks` formed from the families of `UnitPieces`, with its bounds, its
relations with the restriction to `S`, its values in `𝔤^c`, and its expansion at the quadruples at which `Γ_S` is
symmetric and positive definite on the `𝔤`-valued functions on `S`, and the same for the family of `lem:logarithm-walks`
of `log(Γ_S/γ_r)`; `unit_root_perS`: it holds on the walk sequence of a step under the conditions of
`lem:square-root-walks` and `lem:logarithm-walks` on the numbers. -/

open scoped Matrix Matrix.Norms.L2Operator
open MeasureTheory Set

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}

set_option hygiene false in
local notation "WT" => walkSeq S n mw hmw hC

variable {hM : 12 ≤ (WT).L ^ (WT).mM} {hR : 12 * (WT).L ≤ (WT).R}

/-- The walks of the family of `Γ_S(𝐔, 𝐉)^{-1/2}`. -/
abbrev stωT {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ (WT).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW) (γbU : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :=
  Sum.elim (stω₁ hG hD hme heM RW RX hRW2 hRXW γbU Sb)
    (lfW hD (stωF hD RW RX hRW2 hRXW) (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω)

/-- The terms of the family of `Γ_S(𝐔, 𝐉)^{-1/2}`. -/
abbrev stKT {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ (WT).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW) (ccube cE cGam cGam'U γbF γbU γr : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :=
  fun l (Φ : Quad (WT) N) => (restrBonds (sBondSet S n Sb)).comp
    ((Sum.elim (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) •
        stK₁ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU Sb x j Φ)
      (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) •
        lfK hD (sBondSet S n Sb) (stωF hD RW RX hRW2 hRXW) (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb)
          (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K x j Φ) l Φ).comp
      (restrBonds (sBondSet S n Sb)))

/-- The walks of the family of `log(Γ_S(𝐔, 𝐉)/γ_r)`. -/
abbrev stωL {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ (WT).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW) (γbU : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :=
  Sum.elim (stω₁ hG hD hme heM RW RX hRW2 hRXW γbU Sb)
    (lgL hD (stωF hD RW RX hRW2 hRXW) (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω)

/-- The terms of the family of `log(Γ_S(𝐔, 𝐉)/γ_r)`. -/
abbrev stKL {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ (WT).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW) (ccube cE cGam cGam'U γbF γbU γr : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :=
  fun l (Φ : Quad (WT) N) => (restrBonds (sBondSet S n Sb)).comp
    ((Sum.elim (fun j Φ => -∫ x in Ioc 0 γr, stK₁ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU Sb x j Φ)
      (fun l Φ => -((((1 : ℝ) / lgE hD (stωF hD RW RX hRW2 hRXW) (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω l : ℝ) : ℂ) •
        lgT0 hD (sBondSet S n Sb) (stωF hD RW RX hRW2 hRXW) (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb)
          (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K (1 / γr) l Φ)) l Φ).comp
      (restrBonds (sBondSet S n Sb)))

/-- **The families of `Γ_S(𝐔, 𝐉)^{-1/2}` and `log(Γ_S(𝐔, 𝐉)/γ_r)` on the walk sequence of a step** (see the module
documentation). -/
structure UnitRoot {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ (WT).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW)
    (ccube cE cGam cGam' cGam'U γ β aw rM γr γbF γbU δI CT CL : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) : Prop where
  famT : ∃ b, IsWalkFamily G (dataKind (WT)) (dataKind (WT))
    (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) CT 0 (δI / 8)
    (stωT hG hD hme heM RW RX hRW2 hRXW γbU Sb) b
    (stKT hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb)
  restrT : ∀ l Φ, (restrS S n Sb).comp (stKT hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb l Φ) =
      stKT hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb l Φ ∧
    (stKT hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb l Φ).comp (restrS S n Sb) =
      stKT hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb l Φ
  lieT : ∀ l Φ, PresLie G (stKT hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb l Φ)
  expT : ∀ Φ, stGood (G := G) hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) aw Φ →
    ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, stσ Φ σ →
    (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ c, GammaS hG S n ΩD Φ.U Φ.J σ Sb μ c ∈ G.lie) →
    (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ ν ∈ realOn hG (sBondSet S n Sb),
      formB (GammaS hG S n ΩD Φ.U Φ.J σ Sb μ) ν = formB μ (GammaS hG S n ΩD Φ.U Φ.J σ Sb ν)) →
    (∀ μ ∈ realOn hG (sBondSet S n Sb), μ ≠ 0 → 0 < formB (GammaS hG S n ΩD Φ.U Φ.J σ Sb μ) μ) →
    ∃ Sq : (LBond (WT) → Mat) →L[ℂ] (LBond (WT) → Mat),
      Sq = (restrS S n Sb).comp (Sq.comp (restrS S n Sb)) ∧
      IsWalkExpansion (stKT hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb) Φ Sq ∧
      ∀ μ ∈ realOn hG (sBondSet S n Sb), Sq μ ∈ realOn hG (sBondSet S n Sb) ∧
        Sq (Sq (GammaS hG S n ΩD Φ.U Φ.J σ Sb μ)) = μ ∧
        Sq (GammaS hG S n ΩD Φ.U Φ.J σ Sb μ) = GammaS hG S n ΩD Φ.U Φ.J σ Sb (Sq μ) ∧
        (∀ ν ∈ realOn hG (sBondSet S n Sb), formB (Sq μ) ν = formB μ (Sq ν)) ∧
        (μ ≠ 0 → 0 < formB (Sq μ) μ)
  famL : ∃ b, IsWalkFamily G (dataKind (WT)) (dataKind (WT))
    (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) CL 0 (δI / 8)
    (stωL hG hD hme heM RW RX hRW2 hRXW γbU Sb) b
    (stKL hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb)
  restrL : ∀ l Φ, (restrS S n Sb).comp (stKL hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb l Φ) =
      stKL hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb l Φ ∧
    (stKL hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb l Φ).comp (restrS S n Sb) =
      stKL hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb l Φ
  lieL : ∀ l Φ, PresLie G (stKL hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb l Φ)
  expL : ∀ Φ, stGood (G := G) hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) aw Φ →
    ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, stσ Φ σ →
    (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ c, GammaS hG S n ΩD Φ.U Φ.J σ Sb μ c ∈ G.lie) →
    (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ ν ∈ realOn hG (sBondSet S n Sb),
      formB (GammaS hG S n ΩD Φ.U Φ.J σ Sb μ) ν = formB μ (GammaS hG S n ΩD Φ.U Φ.J σ Sb ν)) →
    (∀ μ ∈ realOn hG (sBondSet S n Sb), μ ≠ 0 → 0 < formB (GammaS hG S n ΩD Φ.U Φ.J σ Sb μ) μ) →
    ∃ Lg : (LBond (WT) → Mat) →L[ℂ] (LBond (WT) → Mat),
      Lg = (restrS S n Sb).comp (Lg.comp (restrS S n Sb)) ∧
      IsWalkExpansion (stKL hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb) Φ Lg ∧
      (∀ μ ∈ realOn hG (sBondSet S n Sb), Lg μ ∈ realOn hG (sBondSet S n Sb)) ∧
      ∀ v ∈ realOn hG (sBondSet S n Sb), ∀ l : ℝ, 0 < l →
        GammaS hG S n ΩD Φ.U Φ.J σ Sb v = (l : ℂ) • v → Lg v = ((Real.log (l / γr) : ℝ) : ℂ) • v

/-- An integral of operators of data is an operator of data, whether or not it converges. -/
lemma presLie_integral' {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {a : ℝ}
    {K : ℝ → (LBond S → Mat) →L[ℂ] (LBond S → Mat)} (hK : ∀ x ∈ Ioc (0 : ℝ) a, PresLie G (K x)) :
    PresLie G (∫ x in Ioc 0 a, K x) := by
  by_cases hint : IntegrableOn K (Ioc 0 a)
  · exact presLie_integral hG hK hint
  · rw [show (∫ x in Ioc 0 a, K x) = 0 from integral_undef hint]
    exact fun f _ c => (G.lieCSubmodule hG).zero_mem

/-- **The families of `Γ_S(𝐔, 𝐉)^{-1/2}` and `log(Γ_S(𝐔, 𝐉)/γ_r)` from the families of `UnitPieces`.** -/
theorem unit_root_perS {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (hTL : (WT).L = R₀.L) (h28 : 28 ≤ R₀.L)
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} {hD : GridDirichlet (WT) hM hR ΩD} [Fact (S.IsWide ΩD)] {e m' : ℕ} {hme : m' + 1 ≤ e}
    {heM : e + 1 ≤ (WT).mM} {RW RX : ℕ} {hRW2 : 2 ≤ RW} {hRXW : RX ≤ RW}
    (hsep : 27 * ((20 + 2 * RW) * (WT).L) ≤ (WT).R) (hRM : (WT).L ≤ (WT).R * (WT).L ^ (WT).mM)
    {ccube cE cGam cGam' cGam'U γ β aw rM γr γbF γbU CU δU CIγ δI CinvU γf : ℝ}
    {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))} (hSb : ∀ b ∈ Sb, levelPoint S n b.2 ∈ ΩD)
    (hloc : IsLocalDomains G (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β))
    (P : UnitPieces hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam' cGam'U γ β aw rM γr γbF γbU CU δU CIγ δI CinvU γf
      Sb)
    (hCU : 0 ≤ CU) (hCI : 0 ≤ CIγ) (hδI : 0 < δI) (hIU : δI ≤ δU / 2) (hγ : 1 ≤ γr)
    (hγr : 2 * (R₀.toContSeq).c1 (1 / 2) (δU / 2) * countN2 R₀.L RW * CU ≤ γr)
    (hθ : (R₀.toContSeq).c1 (1 / 2) (δI / 4) * countN2 R₀.L RW *
      ((R₀.toContSeq).c1 (1 / 4) δI * countN2 R₀.L RW * CIγ * (1 + 2 * CU)) ≤ 1 / 2)
    (hθ' : (R₀.toContSeq).c1 (1 / 4) (δI / 4) * countN2 R₀.L RW *
      ((R₀.toContSeq).c1 (1 / 4) δI * countN2 R₀.L RW * CIγ * (1 + 2 * CU)) ≤ 1 / 2)
    (hr : (R₀.toContSeq).r1 (1 / 4) (δI / 4) ≤ (((WT).R * (WT).L ^ (WT).mM : ℕ) : ℝ)) :
    UnitRoot hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam' cGam'U γ β aw rM γr γbF γbU δI
      (4 / Real.pi * γr ^ (1 / 2 : ℝ) * CinvU + 2 / Real.pi * γr ^ (-(1 / 2 : ℝ)) * ((1 + 2 * CU) * 2))
      (2 * γr * CinvU + γr⁻¹ * (1 + 4 * CU)) Sb := by
  obtain ⟨bF, hF⟩ := P.famF
  obtain ⟨bD, hD'⟩ := P.famD
  obtain ⟨bK, hK⟩ := P.famK
  have hγ0 : 0 < γr := zero_lt_one.trans_le hγ
  obtain ⟨bS, h1, h2, h3⟩ := square_root_walks_perS hG (by rw [hTL]; exact h28) hsep hRM Sb hSb hloc
    (stGood (G := G) hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) aw)
    (fun Φ hΦ => hΦ.1) (fun Φ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) => stσ Φ σ) hCU hCI hδI hIU hγ
    (by rw [CoreLean.SFBounds.c1_congr hTL, hTL]; exact hγr) (by rw [CoreLean.SFBounds.c1_congr hTL, CoreLean.SFBounds.c1_congr hTL, hTL]; exact hθ)
    (by rw [r1_congrL hTL]; exact hr) hF P.restrF (fun Φ hΦ => (P.expF Φ hΦ).2) hD' P.restrD P.expD hK P.contK P.expK
  obtain ⟨bL, l1, l2, l3, l4⟩ := log_walks_perS hG (by rw [hTL]; exact h28) hsep hRM Sb hSb hloc
    (stGood (G := G) hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) aw)
    (fun Φ hΦ => hΦ.1) (fun Φ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) => stσ Φ σ) hCU hCI hδI hIU hγ
    (by rw [CoreLean.SFBounds.c1_congr hTL, hTL]; exact hγr) (by rw [CoreLean.SFBounds.c1_congr hTL, CoreLean.SFBounds.c1_congr hTL, hTL]; exact hθ)
    (by rw [r1_congrL hTL]; exact hr) hF P.restrF (fun Φ hΦ => (P.expF Φ hΦ).2) hD' P.restrD P.expD hK P.contK P.expK
    P.lieF P.lieD P.lieK
  -- the terms of `(1_S + sΓ)^{-1}` are operators of data
  have hN : ∀ (s : ℝ) j Φ, PresLie G (lfFN hD (sBondSet S n Sb) (stωF hD RW RX hRW2 hRXW)
      (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb) s j Φ) := by
    rintro s (q | j) Φ
    · intro f hf c
      simp only [Sum.elim_inl, idTerm, ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply]
      exact (G.lieCSubmodule hG).smul_mem _ (hf c)
    · exact presLie_foldr _ (fun ι => presLie_smul hG (P.lieF ι Φ) _) _
  have hL : ∀ (s : ℝ) j Φ, PresLie G (lfK hD (sBondSet S n Sb) (stωF hD RW RX hRW2 hRXW)
      (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb) (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω
      (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K s j Φ) := by
    rintro s (j | j) Φ
    · exact hN s j Φ
    · exact presLie_comp (hN s _ Φ) (presLie_foldr _ (fun i => presLie_comp
        (presLie_neg hG (presLie_smul hG (P.lieD _ Φ) _)) (hN s _ Φ)) _)
  refine ⟨⟨bS, h1.mono_const ?_⟩, h2, ?_, h3, ⟨bL, l1.mono_const ?_⟩, l3, l2, l4⟩
  · rw [CoreLean.SFBounds.c1_congr hTL, CoreLean.SFBounds.c1_congr hTL, hTL]
    have h12 : 0 ≤ 1 + 2 * CU := by linarith only [hCU]
    have hp : 0 ≤ 2 / Real.pi * γr ^ (-(1 / 2 : ℝ)) := by positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hθ']) h12) hp)
  · rintro (j | j) Φ
    · exact presLie_comp (presLie_restrBonds _) (presLie_comp (presLie_integral' hG fun x hx =>
        presLie_smul hG (P.lieK x ⟨hx.1.le, hx.2⟩ j Φ) _) (presLie_restrBonds _))
    · exact presLie_comp (presLie_restrBonds _) (presLie_comp (presLie_integral' hG fun x hx =>
        presLie_smul hG (hL x j Φ) _) (presLie_restrBonds _))
  · rw [CoreLean.SFBounds.c1_congr hTL, CoreLean.SFBounds.c1_congr hTL, hTL]
    have h12 : 0 ≤ 2 * (1 + 2 * CU) := by linarith only [hCU]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hγ0.le))
    have h := mul_le_mul_of_nonneg_left hθ' h12
    rw [← mul_assoc, ← mul_assoc] at h
    linarith only [h]

end WalkFamilies
end CoreLean

end
