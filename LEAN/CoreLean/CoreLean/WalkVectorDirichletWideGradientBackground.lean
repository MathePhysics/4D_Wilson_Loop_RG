import CoreLean.WalkVectorDirichletWideValueGradient
import CoreLean.WalkVectorDirichletWideGradientHolder
import CoreLean.WalkVectorDirichletWideMixedBackground

/-! Output-gradient cutoff estimates in the real background. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  VecUnits Transports CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 5500000 in
/-- Both signed output gradients satisfy the background-field cutoff
estimates at the output block and final lattice scales, including one-site
blocks and exponent zero. -/
theorem retained_vector_walk_gradient_holder_background
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w σ : ℝ, 0 < a_w ∧ 0 < σ ∧
      ∀ βmax : ℝ, βmax < 1 → ∃ C : ℝ, 0 ≤ C ∧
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
                ∀ (p : Bp S) (J : Forms) (m : ℝ), 0 ≤ m →
                  (∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) →
                  ∀ (b : Bool) (i κ : Fin 4) (y : Bp S) (β : ℝ), 0 ≤ β → β ≤ βmax →
                  ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) (Z₀ Zβ : ℝ),
                    0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
                  let Dκ := vectorSignedDiff b (a : ℂ) V κ
                  let B := C * (Z₀ + Zβ) * ((a * aB S y) * Real.exp (-(σ * dB S y p)) * m)
                  Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U₀ β
                    (fun (_ : Unit) x => (ζ x : ℂ) • Dκ (G₀ ((Rc ^ n) J)) i x)) ∧
                  holderNorm S.L (S.toDomSeq.sc y.1) U₀ β
                    (fun (_ : Unit) x => (ζ x : ℂ) • Dκ (cinv P Δ J) i x) ≤ B ∧
                  Summable (fun n : ℕ => holderNorm S.L S.k U₀ β
                    (fun (_ : Unit) x => (ζ x : ℂ) • Dκ (G₀ ((Rc ^ n) J)) i x)) ∧
                  holderNorm S.L S.k U₀ β
                    (fun (_ : Unit) x => (ζ x : ℂ) • Dκ (cinv P Δ J) i x) ≤
                    (((S.L : ℝ) ^ S.k) / aB S y) ^ β * B := by
  obtain ⟨mV, eV, mwV, hmV, hmwV, aV, δV, _, Bg, haV, hδV, _, hBg, hValue⟩ :=
    retained_vector_walk_value_and_gradient G hGc hG hconn L hL
  obtain ⟨mG, eG, mwG, _, _, aG, δG, haG, hδG, hGradient⟩ :=
    retained_vector_walk_gradient_holder G hGc hG hconn L hL
  let σ := min δV δG
  have hσ : 0 < σ := lt_min hδV hδG
  obtain ⟨R₀, _, _, _, hSum⟩ := exists_vector_mixed_summation_threshold L hL hσ hσ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mSum, hmSum⟩ := pow_unbounded_of_one_lt R₀ hL'
  let mw := max (max mwV mwG) mSum
  let aw := min (min aV aG) (1 / (32 * (L : ℝ)))
  have haw : 0 < aw := lt_min (lt_min haV haG) (by positivity)
  let ε₀ := σ / 2 ^ 20
  let E₁ := (L : ℝ) * Real.exp (ε₀ * (16 * L + 2))
  let E₂ := Real.exp (σ * (8 * L + 2))
  refine ⟨max mV mG, max eV eG, mw, hmV.trans (le_max_left _ _),
    hmwV.trans ((le_max_left _ _).trans (le_max_left _ _)), aw, σ, haw, hσ, ?_⟩
  intro βmax hβmax
  let βhi := max βmax (1 / 2)
  have hβhi : βhi < 1 := max_lt hβmax (by norm_num)
  obtain ⟨A₀, Aβ, hA₀, hAβ, hRows⟩ := hGradient (1 / 2) βhi (by norm_num) hβhi
  let K := E₁ * (A₀ + 4 * Aβ + Bg * E₂)
  let C := ((13 * (L : ℝ) + 1) + 3) * K * E₂
  have hK : 0 ≤ K := by dsimp only [K, E₁, E₂]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hPow : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL₁
  have hRM₃ : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hPow), hLr]
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith only [hRM₃, hLr]
  have hSmallA : α₁ ≤ 1 / (32 * (S.L : ℝ)) := by
    rw [hSL]
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ) ^ S.mM * α₀)).trans
      (hSmall.trans (min_le_right _ _))
  have hα : 32 * (S.L : ℝ) * α₁ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 32 * (S.L : ℝ))).1 hSmallA
  have hαF : 12 * (S.L : ℝ) * α₁ ≤ 1 := by
    linarith only [hα, mul_nonneg hLr.le hα₁]
  have hSize : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hPow : R₀ ≤ (S.L : ℝ) ^ S.mM := by
      rw [hSL]
      exact hmSum.le.trans (pow_le_pow_right₀ hL'.le ((le_max_right _ _).trans hmw))
    rw [Nat.cast_mul, Nat.cast_pow]
    exact hPow.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast S.one_le_R))
  obtain ⟨⟨hε, hεUpper⟩, _⟩ := hSum S hSL hSize
  have hwVG : max mwV mwG ≤ S.mM := (le_max_left _ _).trans hmw
  obtain ⟨V, hV, hAgree, _, hGreen⟩ :=
    hValue S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hm') ((le_max_left _ _).trans he₀)
      ((le_max_left _ _).trans hwVG) hRe hn hRM hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨VG, hVG, _, hLocalGradient⟩ :=
    hRows S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hm') ((le_max_right _ _).trans he₀)
      ((le_max_right _ _).trans hwVG) hRe hn hRM hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans ((min_le_left _ _).trans (min_le_right _ _)))
  rw [hVG.trans hV.symm] at hLocalGradient
  have hPaths := (retained_walk_transports_truncD G hM hR hme heM hD hW hRM₃
    (by simpa only [hSL] using hRe) U₀ hU₀ A hα₁ hα hA).1
  rw [← hV] at hPaths
  have hRM₈ : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hPow := pow_le_pow_right₀ hL₁ (show 1 ≤ S.mM by omega)
    rw [pow_one] at hPow
    have h := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 21 * (S.L : ℝ) by positivity)
    nlinarith only [hRM, h, sq_nonneg (S.L : ℝ)]
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro p J m hm hJ b i κ y β hβ hβmax' ζ Z₀ Zβ hZ₀ hZβ hζ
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
  let Dκ := vectorSignedDiff b (a : ℂ) V κ
  let g := Dκ (cinv P Δ J) i
  let f (x : Site (SequenceAverages.N0 S)) := (ζ x : ℂ) • g x
  let v (n : ℕ) (x : Site (SequenceAverages.N0 S)) := Dκ (G₀ ((Rc ^ n) J)) i x
  let W := (a * aB S y) * Real.exp (-(σ * dB S y p)) * m
  have hW₀ : 0 ≤ W := mul_nonneg (mul_nonneg
    (mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le) (Real.exp_pos _).le) hm
  let F₀ := Z₀ * (K * E₂ * W)
  have hF₀ : 0 ≤ F₀ := by dsimp only [F₀, E₂]; positivity
  have hβ₁ : β ≤ 1 := (hβmax'.trans hβmax.le)
  let β' := max β (1 / 2)
  have hββ' : β ≤ β' := le_max_left _ _
  have hβ' : β' ≤ βhi := max_le_max hβmax' le_rfl
  have hGPoint x := (hGreen σ hσ.le (min_le_left _ _) p J m hm hJ i x).2.2 b κ
  have hBig (x : Site (SequenceAverages.N0 S)) (hx : S.dF y.1 x ≤ 16 * S.L + 2) :
      vectorBlockSpacing S x ≤ a * aB S y * E₁ := by
    have h := (pow_sc_le_dF S y.1 x).1
    have he : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 x ≤
        ε₀ * (16 * S.L + 2) :=
      mul_le_mul hεUpper hx (S.dF_nonneg _ _) (by dsimp only [ε₀]; positivity)
    have hf := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (by positivity : 0 ≤ (S.L : ℝ) * (S.L : ℝ) ^ S.toDomSeq.sc y.1)
    exact (mul_le_mul_of_nonneg_left (h.trans hf) (SequenceAverages.a0_pos S).le).trans_eq
      (by dsimp only [a, aB, E₁]; rw [hSL]; ring)
  let H₀ := K * (a * aB S y) * m
  have hH₀ : 0 ≤ H₀ := mul_nonneg
    (mul_nonneg hK (mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le)) hm
  have hStrong (z : Bp S) (hz : dB S y z ≤ 8 * S.L + 2)
      (w : Site (SequenceAverages.N0 S) → ℝ) (hw : BlockHolderCutoff S z β' w 1 4) :
      (1 ≤ S.toDomSeq.sc z.1 →
        holderNorm S.L (S.toDomSeq.sc z.1) V β' (fun (_ : Unit) x => (w x : ℂ) • g x) ≤
          H₀ * Real.exp (-(σ * dB S z p))) ∧
      ∀ x, ‖(w x : ℂ) • g x‖ ≤ H₀ * Real.exp (-(σ * dB S z p)) := by
    have hK₁ : (A₀ * 1 + Aβ * 4) * E₁ ≤ K := by
      dsimp only [K]
      have h := mul_nonneg (by dsimp only [E₁]; positivity : 0 ≤ E₁)
        (mul_nonneg hBg (Real.exp_pos (σ * (8 * L + 2))).le)
      dsimp only [E₂]
      nlinarith only [h]
    have hK₂ : Bg * E₁ * E₂ ≤ K := by
      dsimp only [K]
      have h := mul_nonneg (by dsimp only [E₁]; positivity : 0 ≤ E₁)
        (show 0 ≤ A₀ + 4 * Aβ by positivity)
      nlinarith only [h]
    have hSp : a * aB S z ≤ a * aB S y * E₁ := hBig z.1 (by
      change S.dF y.1 z.1 ≤ _
      change S.dF y.1 z.1 ≤ _ at hz
      linarith only [hz, hLr])
    constructor
    · intro hPos
      have hh := (hLocalGradient σ hσ.le (min_le_right _ _) b β' (le_max_right _ _) hβ'
        z p hPos w 1 4 (by norm_num) (by norm_num) hw i κ J m hm hJ).2
      refine hh.trans ?_
      calc
        _ ≤ (A₀ * 1 + Aβ * 4) * (a * aB S y * E₁) *
            Real.exp (-(σ * dB S z p)) * m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hSp (by positivity)) (Real.exp_pos _).le) hm
        _ = ((A₀ * 1 + Aβ * 4) * E₁) *
            ((a * aB S y) * Real.exp (-(σ * dB S z p)) * m) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hK₁ (by
          exact mul_nonneg (mul_nonneg
            (mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le) (Real.exp_pos _).le) hm)).trans_eq
          (by dsimp only [H₀]; ring)
    · intro x
      by_cases hx : w x = 0
      · simp only [hx, Complex.ofReal_zero, zero_smul, norm_zero]
        positivity
      have hNear : (Blocks.dinf x z.1 : ℝ) < aB S z := by
        dsimp only [aB]
        exact_mod_cast lt_of_not_ge (fun h => hx (hw.supported x h))
      have hd := dF_cube_le S hRM₂ (y := z.1) (z := x) (by
        change (Blocks.dinf x z.1 : ℝ) < 2 * aB S z
        linarith only [hNear, aB_pos S z])
      have hY : S.dF y.1 x ≤ 16 * S.L + 2 := by
        change S.dF y.1 z.1 ≤ _ at hz
        linarith only [S.dF_triangle y.1 z.1 x, hz, hd]
      have hD' : dB S z p ≤ S.dF (bc S.toDomSeq x) p.1 + (8 * S.L + 2) := by
        change S.dF z.1 p.1 ≤ _
        linarith only [S.dF_triangle z.1 (bc S.toDomSeq x) p.1,
          S.dF_triangle z.1 x (bc S.toDomSeq x), hd, dF_bc_le S x]
      have hE : Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) ≤
          E₂ * Real.exp (-(σ * dB S z p)) := by
        dsimp only [E₂]
        rw [← hSL, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hD' hσ.le])
      have hh : ‖(w x : ℂ) • g x‖ ≤ ‖g x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw.norm_le x)
      refine (hh.trans (hGPoint x).2).trans ?_
      have hScale : 0 ≤ a * aB S y * E₁ := mul_nonneg
        (mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le)
        (by dsimp only [E₁]; positivity)
      calc
        _ ≤ Bg * (a * aB S y * E₁) * (E₂ * Real.exp (-(σ * dB S z p))) * m :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (hBig x hY) hBg) hE
            (Real.exp_pos _).le (mul_nonneg hBg hScale)) hm
        _ = (Bg * E₁ * E₂) * ((a * aB S y) * Real.exp (-(σ * dB S z p)) * m) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hK₂ (by
          exact mul_nonneg (mul_nonneg
            (mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le) (Real.exp_pos _).le) hm)).trans_eq
          (by dsimp only [H₀]; ring)
  have hTrans x x' (γ : List (Bond (SequenceAverages.N0 S)))
      (hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1) (hγ : IsShortest x x' γ)
      (hx : (Blocks.dinf x' y.1 : ℝ) < aB S y) : ‖Ad (V.hol γ) (g x')‖ ≤ 2 * ‖g x'‖ := by
    have hEnd : Blocks.dinf (pend x γ) y.1 < S.L ^ S.toDomSeq.sc y.1 := by
      rw [hγ.2.1]
      dsimp only [aB] at hx
      exact_mod_cast hx
    exact hPaths y x γ (Or.inr hEnd) hγ.1 (hγ.2.2.trans_le hd) _
  obtain ⟨hLocalV, hSup⟩ := block_holder_cutoff_weaken_of_near_bounds S V y p g
    hβ hββ' (hβ'.trans hβhi.le) hH₀ (by norm_num : (0 : ℝ) ≤ 2) hσ.le hRM₈ hTrans hStrong ζ hZ₀ hZβ hζ
  have hF (x) : ‖f x‖ ≤ F₀ :=
    (hSup x).trans_eq (by dsimp only [F₀, E₂, H₀, W]; rw [hSL]; ring)
  have hComp := (retained_walk_holder_compare_truncD S G hW hRM₃ U₀ hU₀ A hα₁ hα hA
    y hβ₁ hF₀ f hF (fun x hx => by
      simp only [f, hζ.supported x hx, Complex.ofReal_zero, zero_smul])).2
  rw [← hV] at hComp
  have hUnit (μ x) : (U₀ μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hU₀ μ x)
  have hPath : VectorBlockTransports S U₀ y 2 := by
    intro z γ _ _ _ Z
    rw [SupportCont.opNorm_Ad_unitary (hol_unitary U₀ hUnit γ)]
    linarith only [norm_nonneg Z]
  have hPoint (x) : Summable (fun n => ‖v n x‖) := (hGPoint x).1
  have hs := block_cutoff_summable_of_pointwise S U₀ y hβ₁ hZ₀ hPath ζ hζ v hPoint
  have hLead : holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => f x) ≤
      (13 * (L : ℝ) + 1) * (Z₀ + Zβ) * (K * E₂ * W) :=
    hLocalV.trans_eq (by dsimp only [E₂, H₀, W]; rw [hSL]; ring)
  have hReal := hComp.trans (add_le_add hLead (mul_le_of_le_one_left hF₀ hαF))
  have hBnd : holderNorm S.L (S.toDomSeq.sc y.1) U₀ β (fun (_ : Unit) x => f x) + 2 * F₀ ≤
      C * (Z₀ + Zβ) * W := by
    refine (add_le_add hReal le_rfl).trans ?_
    dsimp only [C, F₀]
    nlinarith only [mul_nonneg hZβ (show 0 ≤ K * E₂ * W by dsimp only [E₂]; positivity)]
  refine ⟨hs, (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * F₀)).trans hBnd, ?_, ?_⟩
  · classical
    let Fv (n : ℕ) := Z₀ * ∑ z : Site (SequenceAverages.N0 S), ‖v n z‖
    let Q := (((S.L : ℝ) ^ S.k) / aB S y) ^ β
    have hFv : Summable Fv := (summable_sum fun x _ => hPoint x).mul_left Z₀
    refine Summable.of_nonneg_of_le (fun _ => holderNorm_nonneg) ?_ ((hs.add (hFv.mul_left 2)).mul_left Q)
    intro n
    have hFv₀ : 0 ≤ Fv n := by dsimp only [Fv]; positivity
    have hvF (x) : ‖(ζ x : ℂ) • v n x‖ ≤ Fv n := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hζ.norm_le x) (Finset.single_le_sum (fun z _ => norm_nonneg (v n z))
        (Finset.mem_univ x)) (norm_nonneg _) hZ₀
    exact holderNorm_unitary_scale_upper U₀ hUnit S.Lpos hβ hFv₀
      (fun x => (ζ x : ℂ) • v n x) hvF
  · exact (holderNorm_unitary_scale_upper (j := S.toDomSeq.sc y.1) (k := S.k)
      U₀ hUnit S.Lpos hβ hF₀ f hF).trans
        (mul_le_mul_of_nonneg_left hBnd (by positivity))

end WalkLocal
end CoreLean
