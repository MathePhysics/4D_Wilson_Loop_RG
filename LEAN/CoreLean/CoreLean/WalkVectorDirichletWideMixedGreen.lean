import CoreLean.WalkVectorDirichletWideFirstApproximation
import CoreLean.WalkVectorDirichletWideContraction
import CoreLean.WalkVectorDirichletHolderMixedGreen

/-! The mixed Hölder estimate for the actual retained vector Green series. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  VecUnits Transports CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5000000 in
-- The inverse, the weighted remainder, and the two cutoff bounds use the same extension.
/-- The mixed Green series converges absolutely in the cutoff Hölder
seminorm, and the compressed Green operator satisfies the resulting
bound from wide-field regularity. The coefficients are uniform for
both signs and for each compact interior exponent interval. -/
theorem retained_vector_walk_mixed_green_holder
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w σ : ℝ, 0 < a_w ∧ 0 < σ ∧
      ∀ βlo βhi : ℝ, 0 < βlo → βhi < 1 → ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ S : SeqDom, S.L = L →
        ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
          {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
          10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
          21 * L ≤ S.L ^ (e - m') →
          (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
          21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            LatticeKappa.IsGField G U₀ →
            (S.toDomSeq).RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
            ∀ (A : Form1 N (SequenceAverages.N0 S)),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
              ∀ α₁ : ℝ, 0 ≤ α₁ →
              RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
              ∀ U : Config N (SequenceAverages.N0 S),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
              (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
              ∃ V : Config N (SequenceAverages.N0 S),
                V = (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) ∧
                (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) ∧
                let D := S.ef ⁻¹' ΩD
                let a := SequenceAverages.a0 S
                let Forms := Form1 N (SequenceAverages.N0 S)
                let Op := Module.End ℂ Forms
                let P : Op := piF1 hG D
                let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
                  (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
                let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
                let F := vectorCubeGreen hM hR hme heM hD hG V
                let G₀ := WalkIdentities.G0 H F
                let R : Op := P * WalkIdentities.RG (Asop S hG V) (Asop S hG V - Δ)
                  (vectorCubeProjectionPart hM hR hme heM hD hG V) H F * P
                let Rc := LinearMap.toContinuousLinearMap R
                ∀ (b d : Bool) (β : ℝ), βlo ≤ β → β ≤ βhi → ∀ (y p : Bp S),
                  1 ≤ S.toDomSeq.sc y.1 →
                  ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) (Z₀ Zβ : ℝ),
                    0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
                  ∀ (i κ ν : Fin 4) (J : Forms) (m B : ℝ), 0 ≤ m → 0 ≤ B →
                  (∀ i x, ‖J i x‖ ≤ m) →
                  (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) x => J i x) ≤ B) →
                  (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
                  let Jd := vectorSignedDiff d (a : ℂ) V ν J
                  let D₁ := vectorSignedDiff b (a : ℂ) V κ
                  Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) V β
                    (fun (_ : Unit) x => (ζ x : ℂ) • D₁ (G₀ ((Rc ^ n) Jd)) i x)) ∧
                  holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => (ζ x : ℂ) •
                    D₁ (cinv P Δ Jd) i x) ≤
                    (C₀ * Z₀ + C₁ * Zβ) * Real.exp (-(σ * dB S y p)) * (B + m) := by
  obtain ⟨mC, eC, mwC, hmC, hmwC, aC, τ, CR, cR, haC, hτ, hCR, hcR, hCon⟩ :=
    retained_vector_walk_contraction_and_series G hGc hG hconn L hL
  obtain ⟨mD, eD, mwD, _, _, aD, rD, haD, hrD, hDiff⟩ :=
    retained_vector_walk_signed_source_remainder G hGc hG hconn L hL
  obtain ⟨mF, eF, mwF, _, _, aF, ρF, ρ, haF, hρF, hρ, hFirst⟩ :=
    retained_vector_walk_mixed_first_approximation G hGc hG hconn L hL
  let m₀ := max mC (max mD mF)
  let aw := min aC (min aD aF)
  let σ := min (τ / 8) (min (rD / 2) (ρ / 8))
  have hσ : 0 < σ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hστ₈ : σ ≤ τ / 8 := min_le_left _ _
  have hσD : σ ≤ rD / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hσρ₈ : σ ≤ ρ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hσD' : σ ≤ rD := hσD.trans (by linarith only [hrD])
  have hσρ : σ ≤ ρ := hσρ₈.trans (by linarith only [hρ])
  obtain ⟨RM, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hσ hσ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hL₀ : (0 : ℝ) ≤ L := (zero_lt_one.trans hL').le
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt RM hL'
  obtain ⟨mHalf, hmHalf⟩ := pow_unbounded_of_one_lt (2 * CR * (L : ℝ) * cR) hL'
  let e₀ := max eC (max eD eF)
  let mw := max mwC (max mwD (max mwF (max mSum mHalf)))
  refine ⟨m₀, e₀, mw, hmC.trans (le_max_left _ _), hmwC.trans (le_max_left _ _),
    aw, σ, lt_min haC (lt_min haD haF), hσ, ?_⟩
  intro βlo βhi hlo hhi
  obtain ⟨CD, hCD, hRemainder⟩ := hDiff βlo βhi hlo hhi
  obtain ⟨A₀, Aβ, B₀, Bβ, hA₀, hAβ, hB₀, hBβ, hLeading⟩ := hFirst βlo βhi hlo hhi
  let C₀ := A₀ + 2 * B₀ * L * c * CD
  let Cβ := Aβ + 2 * Bβ * L * c * CD
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hCβ : 0 ≤ Cβ := by dsimp only [Cβ]; positivity
  refine ⟨C₀, Cβ, hC₀, hCβ, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hmC' : mC ≤ m' := (le_max_left _ _).trans hm'
  have hmD' : mD ≤ m' := ((le_max_left _ _).trans (le_max_right _ _)).trans hm'
  have hmF' : mF ≤ m' := ((le_max_right _ _).trans (le_max_right _ _)).trans hm'
  have heC' : eC ≤ e := (le_max_left _ _).trans he₀
  have heD' : eD ≤ e := ((le_max_left _ _).trans (le_max_right _ _)).trans he₀
  have heF' : eF ≤ e := ((le_max_right _ _).trans (le_max_right _ _)).trans he₀
  have hwC : mwC ≤ S.mM := (le_max_left _ _).trans hmw
  have hwD : mwD ≤ S.mM := ((le_max_left _ _).trans (le_max_right _ _)).trans hmw
  have hwF : mwF ≤ S.mM := ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hmw
  have hw : max mSum mHalf ≤ S.mM := ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hmw
  obtain ⟨V, hV, hAgree, hConData⟩ :=
    hCon S hSL hM hR hme heM hTor he hmC' heC' hwC hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  obtain ⟨VD, hVD, _, hDData⟩ :=
    hRemainder S hSL hM hR hme heM hTor he hmD' heD' hwD hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨VF, hVF, _, hFData⟩ :=
    hLeading S hSL hM hR hme heM hTor he hmF' heF' hwF hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [hVD.trans hV.symm] at hDData
  rw [hVF.trans hV.symm] at hFData
  obtain ⟨hNorm, _, hInv, hRatio, hSumR, hRemainderBlock, _⟩ := hConData
  have hPow (n : ℕ) (hn : n ≤ S.mM) : (L : ℝ) ^ n ≤ (S.L : ℝ) ^ S.mM := by
    rw [hSL]
    exact pow_le_pow_right₀ hL'.le hn
  have hMp : 0 < (S.L : ℝ) ^ S.mM := pow_pos (by rw [hSL]; positivity) _
  have hM₁ : 1 ≤ (S.L : ℝ) ^ S.mM := by rw [hSL]; exact one_le_pow₀ hL'.le
  have hasR : (1 : ℝ) ≤ S.R := by exact_mod_cast (show 1 ≤ S.R by omega)
  have hSize : RM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hmSum.le.trans ((hPow _ ((le_max_left _ _).trans hw)).trans
      (le_mul_of_one_le_left hMp.le hasR))
  let bR := CR / (S.L : ℝ) ^ S.mM
  have hbR : 0 ≤ bR := div_nonneg hCR hMp.le
  have hHalf : bR * (S.L : ℝ) * cR ≤ 1 / 2 := by
    have he := hmHalf.le.trans (hPow _ ((le_max_right _ _).trans hw))
    calc
      _ = (CR * (L : ℝ) * cR) / (S.L : ℝ) ^ S.mM := by dsimp only [bR]; rw [hSL]; ring
      _ ≤ _ := (div_le_iff₀ hMp).2 (by linarith only [he])
  obtain ⟨⟨hε₀, hε⟩, hSumS⟩ := hSum S hSL hSize
  norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hε
  have hRate : σ ≤ (ρ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 := by
    linarith only [hε, hσρ₈, hσ]
  have hRateR : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ τ / 2 := by
    linarith only [hε, hστ₈, hσ]
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro b d β hβlo hβhi y p hy ζ Z₀ Zβ hZ₀ hZβ hζ i κ ν J m B hm hB hJ hJH hSrc
  obtain ⟨hRow, hLead⟩ := hFData b d β hβlo hβhi y p hy ζ Z₀ Zβ hZ₀ hZβ hζ
  let Bζ := B₀ * Z₀ + Bβ * Zβ
  let Aζ := A₀ * Z₀ + Aβ * Zβ
  let Dζ := CD * (B + m)
  let E := Real.exp (-(σ * dB S y p))
  let M₀ := Aζ * E * (B + m)
  have hBζ : 0 ≤ Bζ := by dsimp only [Bζ]; positivity
  have hAζ : 0 ≤ Aζ := by dsimp only [Aζ]; positivity
  have hDζ : 0 ≤ Dζ := by dsimp only [Dζ]; positivity
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀, E]; positivity
  have hsmall := hRatio
  change bR * (S.L : ℝ) * cR < 1 at hsmall
  have h := vector_dirichlet_green_mixed_holder_of_rows hG hM hR hme heM hD
    V b d y p i κ ν ζ hσ.le hBζ hbR hc hcR hDζ hM₀ hRate hRateR hsmall
    hSumR (hSumS _ hRate y) J hNorm hInv hRemainderBlock
    (fun z f n hn hf hs => (hFData b d β hβlo hβhi y z hy ζ Z₀ Zβ hZ₀ hZβ hζ).1 i κ f n hn hf hs)
  have hR := hDData d β hβlo hβhi p ν J m B hm hB hJ hJH hSrc
  have hh := h (by
    intro j x
    rw [zpow_neg_one]
    have hBound := hR j x
    have hC : CD / (S.L : ℝ) ^ S.mM ≤ CD := div_le_self hCD hM₁
    have hE : Real.exp (-(rD * S.dF (bc S.toDomSeq x) p.1)) ≤
        Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hσD' (S.dF_nonneg _ _)))
    exact hBound.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (add_nonneg hB hm))
        (inv_nonneg.mpr (vectorBlockSpacing_pos S x).le))
      hE (Real.exp_pos _).le (mul_nonneg hDζ (inv_nonneg.mpr (vectorBlockSpacing_pos S x).le))))
    (by
      have he : Real.exp (-(ρ * dB S y p)) ≤ E := Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_right hσρ (dB_nonneg S y p)))
      exact (hLead i κ ν J m B hm hB hJ hJH hSrc).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hAζ) (add_nonneg hB hm)))
  refine ⟨hh.1, hh.2.trans ?_⟩
  let K := Bζ * (S.L : ℝ) * c * E * Dζ
  have hK : 0 ≤ K := by dsimp only [K, E]; positivity
  have hDen : 0 < 1 - bR * (S.L : ℝ) * cR := by linarith only [hHalf]
  have hTail : K / (1 - bR * (S.L : ℝ) * cR) ≤ 2 * K := by
    apply (div_le_iff₀ hDen).2
    nlinarith only [mul_le_mul_of_nonneg_left hHalf hK]
  calc
    _ ≤ M₀ + 2 * K := add_le_add le_rfl hTail
    _ = _ := by dsimp only [M₀, K, Aζ, Bζ, Dζ, E, C₀, Cβ]; rw [hSL]; ring

end WalkLocal
end CoreLean
