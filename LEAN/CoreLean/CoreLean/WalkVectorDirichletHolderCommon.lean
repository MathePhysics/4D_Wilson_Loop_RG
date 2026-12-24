module

public import CoreLean.WalkVectorDirichletWideGradientBackground
public import CoreLean.WalkVectorDirichletWideSourceBackground

@[expose] public section

/-! Common thresholds and rate for the vector Green Holder estimates. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  VecUnits Transports CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The two one-sided and the mixed vector Hölder estimates on the
compressed Green operator, in the real background transports. -/
def VectorWalkHolderClaims (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ V : Config N (SequenceAverages.N0 S))
    (β₀ ε C C' r : ℝ) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let a := SequenceAverages.a0 S
  let P := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let F := cinv P Δ
  ∀ (β : ℝ), 0 ≤ β → β ≤ β₀ → ∀ (y z : Bp S) (b d : Bool) (i κ ν : Fin 4)
    (J : Form1 N (SequenceAverages.N0 S)) (m : ℝ), 0 ≤ m →
    (∀ i x, ‖J i x‖ ≤ m) → (∀ i x, aB S z ≤ (Blocks.dinf x z.1 : ℝ) → J i x = 0) →
    ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) (Z₀ Zβ : ℝ), 0 ≤ Z₀ → 0 ≤ Zβ →
    BlockHolderCutoff S y β ζ Z₀ Zβ →
    let D₁ := vectorSignedDiff b (a : ℂ) V κ
    let Jd := vectorSignedDiff d (a : ℂ) V ν J
    let B := C * (Z₀ + Zβ) * ((a * aB S y) * Real.exp (-(r * dB S y z)) * m)
    let Hβ (f : Form1 N (SequenceAverages.N0 S)) :=
      holderNorm S.L (S.toDomSeq.sc y.1) U₀ β (fun (_ : Unit) x => (ζ x : ℂ) • f i x)
    Hβ (D₁ (F J)) ≤ B ∧ Hβ (F Jd) ≤ B ∧
      (β + ε ≤ 1 → ∀ H : ℝ, 0 ≤ H →
        (∀ i, holderNorm S.L (S.toDomSeq.sc z.1) U₀ (β + ε) (fun (_ : Unit) x => J i x) ≤ H) →
        Hβ (D₁ (F Jd)) ≤ C' * (Z₀ + Zβ) * Real.exp (-(r * dB S y z)) * (H + m))
-- The three estimates have the same canonical field and the same compressed inverse.
/-- The one-sided and mixed background Hölder bounds with a common rate and
size threshold, including prescribed lower bounds for the two coefficients. -/
theorem retained_vector_walk_holder_common (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧ ∃ a_w σ : ℝ, 0 < a_w ∧ 0 < σ ∧
      ∀ β₀ ε K K' : ℝ, 0 ≤ β₀ → β₀ < 1 → 0 < ε → ε ≤ 1 →
        ∃ C C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ K ≤ C ∧ K' ≤ C' ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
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
        ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
        ∀ U : Config N (SequenceAverages.N0 S),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
          (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
        ∀ r : ℝ, r ≤ σ →
          VectorWalkHolderClaims S hG ΩD U₀
            (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) β₀ ε C C' r := by
  obtain ⟨mG, eG, mwG, hmG, hmwG, aG, σG, haG, hσG, hGradient⟩ :=
    retained_vector_walk_gradient_holder_background G hGc hG hconn L hL
  obtain ⟨mS, eS, mwS, hmS, hmwS, aS, σS, haS, hσS, hSource⟩ :=
    retained_vector_walk_source_holder_background G hGc hG hconn L hL
  obtain ⟨mH, eH, mwH, hmH, hmwH, aH, σH, haH, hσH, hMixed⟩ :=
    retained_vector_walk_mixed_green_holder_background G hGc hG hconn L hL
  let m₀ := max mG (max mS mH)
  let e₀ := max eG (max eS eH)
  let m_w := max mwG (max mwS mwH)
  let a_w := min aG (min aS aH)
  let σ := min σG (min σS σH)
  refine ⟨m₀, e₀, m_w, hmG.trans (le_max_left _ _), hmwG.trans (le_max_left _ _), a_w, σ,
    lt_min haG (lt_min haS haH), lt_min hσG (lt_min hσS hσH), ?_⟩
  intro β₀ ε K K' hβ₀ hβ₀' hε hε'
  obtain ⟨CG, hCG, hGrad⟩ := hGradient β₀ hβ₀'
  obtain ⟨CS, hCS, hSource⟩ := hSource β₀ hβ₀'
  obtain ⟨CH, hCH, hMixed⟩ := hMixed β₀ ε hβ₀ hβ₀' hε hε'
  let C := max K (max (CG * Real.exp (σG * (8 * (L : ℝ) ^ 2 + 2))) CS)
  let C' := max K' CH
  have hC : 0 ≤ C := hCS.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC' : 0 ≤ C' := hCH.trans (le_max_right _ _)
  refine ⟨C, C', hC, hC', le_max_left _ _, le_max_left _ _, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA U hU hSmall r hr
  obtain ⟨VG, hVG, _, hGrad⟩ := hGrad S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hm)
    ((le_max_left _ _).trans he₀) ((le_max_left _ _).trans hmw) hRe hn hRM hD hW
    U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  obtain ⟨VS, hVS, _, hSrc⟩ := hSource S hSL hM hR hme heM hTor he
    ((le_max_left _ _).trans ((le_max_right _ _).trans hm)) ((le_max_left _ _).trans ((le_max_right _ _).trans he₀))
    ((le_max_left _ _).trans ((le_max_right _ _).trans hmw)) hRe hn hRM hD hW
    U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA U hU (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨VH, hVH, _, hMix⟩ := hMixed S hSL hM hR hme heM hTor he
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm)) ((le_max_right _ _).trans ((le_max_right _ _).trans he₀))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hmw)) hRe hn hRM hD hW
    U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA U hU (hSmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  unfold VectorWalkHolderClaims
  intro D a P Δ F β hβ hβmax y z b d i κ ν J m hm hJ hJs ζ Z₀ Zβ hZ₀ hZβ hζ D₁ Jd B Hβ
  let V : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x
  change VG = V at hVG
  change VS = V at hVS
  change VH = V at hVH
  subst VG
  subst VS
  subst VH
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM₈ : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hmw₁ : 1 ≤ S.mM := by have hh := hmwG.trans ((le_max_left _ _).trans hmw); omega
    have hPow := pow_le_pow_right₀ hL₁ hmw₁
    rw [pow_one] at hPow
    have h := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 21 * (S.L : ℝ) by positivity)
    nlinarith only [hRM, h, sq_nonneg (S.L : ℝ)]
  let Znear := 8 * (S.L : ℝ) ^ 2 + 2
  let E := Real.exp (σG * Znear)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hJg (j : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      ‖J j x‖ ≤ (m * E) * Real.exp (-(σG * S.dF (bc S.toDomSeq x) z.1)) := by
    by_cases hx : (Blocks.dinf x z.1 : ℝ) < aB S z
    · have hnB : bc S.toDomSeq x ∈ nearB S z.1 := Finset.mem_filter.2
        ⟨bc_mem_detB S x, x, mem_blk_bc S x, by unfold aB at hx; linarith only
          [hx, show (0 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc z.1 by positivity]⟩
      have hd := dF_nearB S hRM₈ hnB
      refine (hJ j x).trans ?_
      dsimp only [E]
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hm (Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hd hσG.le]))
    · rw [hJs j x (le_of_not_gt hx), norm_zero]
      positivity
  have hDecay (r' : ℝ) (hr' : σ ≤ r') : Real.exp (-(r' * dB S y z)) ≤ Real.exp (-(r * dB S y z)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hr.trans hr') (dB_nonneg S _ _)))
  have hCG' : CG * E ≤ C := by
    dsimp only [C, E, Znear]
    rw [hSL]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hCS' : CS ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hA₀ : 0 ≤ a * aB S y := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hGrad' := (hGrad z J (m * E) (mul_nonneg hm hE) hJg b i κ y β hβ hβmax ζ Z₀ Zβ hZ₀ hZβ hζ).2.1
  have hSrc' := (hSrc z J m hm hJ hJs d i ν y β hβ hβmax ζ Z₀ Zβ hZ₀ hZβ hζ).2.1
  refine ⟨?_, ?_, fun hβε H hH hJH => ?_⟩
  · refine hGrad'.trans ?_
    change CG * (Z₀ + Zβ) * ((a * aB S y) * Real.exp (-(σG * dB S y z)) * (m * E)) ≤ B
    calc
      _ = (CG * E) * ((Z₀ + Zβ) * (a * aB S y) * m) * Real.exp (-(σG * dB S y z)) := by ring
      _ ≤ C * ((Z₀ + Zβ) * (a * aB S y) * m) * Real.exp (-(r * dB S y z)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hCG' (by positivity)) (hDecay _ (min_le_left _ _))
          (Real.exp_pos _).le (by positivity)
      _ = _ := by dsimp only [B]; ring
  · refine hSrc'.trans ?_
    dsimp only [B]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCS' (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hDecay _ ((min_le_right _ _).trans (min_le_left _ _))) hA₀) hm) (by positivity) (by positivity)
  · have h := (hMix b d β hβ hβmax hβε y z ζ Z₀ Zβ hZ₀ hZβ hζ i κ ν J m H hm hH hJ hJH hJs).2.1
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (hDecay _ ((min_le_right _ _).trans (min_le_right _ _))) (Real.exp_pos _).le (by positivity)) (by positivity)

end CoreLean.WalkLocal
