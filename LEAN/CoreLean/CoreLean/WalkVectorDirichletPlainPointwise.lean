module

public import CoreLean.WalkVectorDirichletWideLaplacian
public import CoreLean.WalkVectorDirichletWideSourceGradient
public import CoreLean.WalkVectorDirichletWideMixedGreenPointwise
public import CoreLean.WalkDirichletWideHolderCompare
public import CoreLean.WalkScalarDirichletMixedSupWalk

@[expose] public section

/-! Common pointwise estimates for the concrete vector Green operator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  VecUnits Transports CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The value, signed gradients, Laplacian and mixed pointwise estimates. -/
def VectorWalkPointwiseClaims (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ V : Config N (SequenceAverages.N0 S))
    (ε C C' r : ℝ) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let a := SequenceAverages.a0 S
  let P := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let F := cinv P Δ
  ∀ (p : Bp S) (J : Form1 N (SequenceAverages.N0 S)) (m : ℝ), 0 ≤ m →
    (∀ i x, ‖J i x‖ ≤ m) →
    ∀ (b d : Bool) (i κ ν : Fin 4) (x : Site (SequenceAverages.N0 S)),
      let D₁ := vectorSignedDiff b (a : ℂ) V κ
      let Jd := vectorSignedDiff d (a : ℂ) V ν J
      let E := Real.exp (-(r * S.dF (bc S.toDomSeq x) p.1))
      let h := vectorBlockSpacing S x
      ((∀ i z, bc S.toDomSeq z ≠ p.1 → J i z = 0) →
        ‖F J i x‖ ≤ C * h ^ 2 * E * m ∧
        ‖D₁ (F J) i x‖ ≤ C * h * E * m ∧
        ‖F Jd i x‖ ≤ C * h * E * m ∧
        ‖Lap (a : ℂ) V (F J i) x‖ ≤ C * E * m) ∧
      ((∀ i z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → J i z = 0) →
        ∀ B : ℝ, 0 ≤ B →
          (∀ j, holderNorm S.L (S.toDomSeq.sc p.1) U₀ ε (fun (_ : Unit) z => J j z) ≤ B) →
          ‖D₁ (F Jd) i x‖ ≤ C' * E * (B + m))

/-- Enlarging the two constants preserves the vector pointwise profiles. -/
theorem VectorWalkPointwiseClaims.mono (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ V : Config N (SequenceAverages.N0 S))
    {ε C C' B B' r : ℝ} (hC : C ≤ B) (hC' : C' ≤ B')
    (h : VectorWalkPointwiseClaims S hG ΩD U₀ V ε C C' r) :
    VectorWalkPointwiseClaims S hG ΩD U₀ V ε B B' r := by
  unfold VectorWalkPointwiseClaims
  intro D a P Δ F p J m hm hJ b d i κ ν x D₁ Jd E hsp
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hs : 0 ≤ hsp := by
    have hA := SequenceAverages.a0_pos S
    dsimp only [hsp, vectorBlockSpacing]
    positivity
  refine ⟨?_, ?_⟩
  · intro hp
    obtain ⟨hV, hGrad, hSource, hLap⟩ := (h p J m hm hJ b d i κ ν x).1 hp
    have hfirst := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hs) hE) hm
    exact ⟨hV.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hs _)) hE) hm), hGrad.trans hfirst,
      hSource.trans hfirst, hLap.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hE) hm)⟩
  · intro hp A hA hJH
    exact ((h p J m hm hJ b d i κ ν x).2 hp A hA hJH).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hE) (add_nonneg hA hm))
/-- One choice of thresholds and rate suffices for the pointwise vector
estimates. The mixed source bound is measured in the real background
transports. -/
theorem retained_vector_walk_pointwise_bounds (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧ ∃ a_w σ C : ℝ, 0 < a_w ∧ 0 < σ ∧ 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C' : ℝ, 0 ≤ C' ∧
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
          S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
        ∀ (A : Form1 N (SequenceAverages.N0 S)),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
        ∀ U : Config N (SequenceAverages.N0 S),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
          (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
        ∀ r : ℝ, 0 ≤ r → r ≤ σ →
          VectorWalkPointwiseClaims S hG ΩD U₀
            (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) ε C C' r := by
  obtain ⟨mV, eV, mwV, hmV, hmwV, aV, rV, BV, BG, haV, hrV, hBV, hBG, hValue⟩ :=
    retained_vector_walk_value_and_gradient G hGc hG hconn L hL
  obtain ⟨mL, eL, mwL, _, _, aL, rL, BL, haL, hrL, hBL, hLap⟩ :=
    retained_vector_walk_laplacian_of_boundary G hGc hG hconn L hL
  obtain ⟨mS, eS, mwS, _, _, aS, rS, BS, haS, hrS, hBS, hSource⟩ :=
    retained_vector_walk_source_gradient_of_boundary G hGc hG hconn L hL
  obtain ⟨mM, eM, mwM, _, _, aM, rM, haM, hrM, hMixed⟩ :=
    retained_vector_walk_mixed_green_pointwise G hGc hG hconn L hL
  let m₀ := max mV (max mL (max mS mM))
  let e₀ := max eV (max eL (max eS eM))
  let m_w := max mwV (max mwL (max mwS mwM))
  let aP := 1 / (32 * (L : ℝ))
  have haP : 0 < aP := by
    have hLr : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    dsimp only [aP]
    positivity
  let aw := min aV (min aL (min aS (min aM aP)))
  let σ := min rV (min rL (min rS rM))
  let C := max BV (max BG (max BL BS))
  have haw : 0 < aw := lt_min haV (lt_min haL (lt_min haS (lt_min haM haP)))
  have hσ : 0 < σ := lt_min hrV (lt_min hrL (lt_min hrS hrM))
  have hC : 0 ≤ C := hBV.trans (le_max_left _ _)
  refine ⟨m₀, e₀, m_w, hmV.trans (le_max_left _ _), hmwV.trans (le_max_left _ _),
    aw, σ, C, haw, hσ, hC, ?_⟩
  intro ε hε hε₁
  let β := min ε (1 / 2)
  have hβ : 0 < β := lt_min hε (by norm_num)
  have hβ₁ : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨BM, hBM, hMixed'⟩ := hMixed β β hβ hβ₁
  refine ⟨2 * BM, by positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm he₀ hmw hRe hn hRM ΩD hD hWide
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall r hr hrσ
  simp only [m₀, max_le_iff] at hm
  simp only [e₀, max_le_iff] at he₀
  simp only [m_w, max_le_iff] at hmw
  simp only [aw, le_min_iff] at hSmall
  rcases hm with ⟨hmV', hmL', hmS', hmM'⟩
  rcases he₀ with ⟨heV', heL', heS', heM'⟩
  rcases hmw with ⟨hmwV', hmwL', hmwS', hmwM'⟩
  rcases hSmall with ⟨hSmV, hSmL, hSmS, hSmM, hSmP⟩
  obtain ⟨VV, hVV, _, _, hV⟩ := hValue S hSL hM hR hme heM hTor he hmV' heV' hmwV' hRe hn hRM hD hWide
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmV
  obtain ⟨VL, hVL, _, hL'⟩ := hLap S hSL hM hR hme heM hTor he hmL' heL' hmwL' hRe hn hRM hD hWide
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmL
  obtain ⟨VS, hVS, _, hS'⟩ := hSource S hSL hM hR hme heM hTor he hmS' heS' hmwS' hRe hn hRM hD hWide
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmS
  obtain ⟨VM, hVM, _, _, hM'⟩ := hMixed' S hSL hM hR hme heM hTor he hmM' heM' hmwM' hRe hn hRM hD hWide
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmM
  unfold VectorWalkPointwiseClaims
  intro D a P Δ F p J m hm hJ b d i κ ν x D₁ Jd E h
  let V : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x
  change VV = V at hVV
  change VL = V at hVL
  change VS = V at hVS
  change VM = V at hVM
  subst VV
  subst VL
  subst VS
  subst VM
  have hrV' : r ≤ rV := hrσ.trans (min_le_left _ _)
  have hrL' : r ≤ rL := hrσ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrS' : r ≤ rS := hrσ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrM' : r ≤ rM := hrσ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hEnv (τ : ℝ) (hSrc : ∀ i z, bc S.toDomSeq z ≠ p.1 → J i z = 0) (j z) :
      ‖J j z‖ ≤ m * Real.exp (-(τ * S.dF (bc S.toDomSeq z) p.1)) := by
    by_cases hz : bc S.toDomSeq z = p.1
    · simpa only [hz, S.dF_self, mul_zero, neg_zero, Real.exp_zero, mul_one] using hJ j z
    · rw [hSrc j z hz, norm_zero]
      positivity
  have hDcy (τ : ℝ) (hτ : r ≤ τ) : Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) ≤ E :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hτ (S.dF_nonneg _ _)))
  have hH : 0 ≤ h := by dsimp only [h, vectorBlockSpacing]; have := SequenceAverages.a0_pos S; positivity
  refine ⟨?_, ?_⟩
  · intro hSrc
    obtain ⟨_, hv, hg⟩ := hV r hr hrV' p J m hm (hEnv r hSrc) i x
    have hl := hL' r hr hrL' p J m hm (hEnv r hSrc) i x
    have hs := (hS' d p J m hm (hEnv rS hSrc) ν).2 i x
    have hBG' : BG ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hBL' : BL ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hBS' : BS ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨hv.trans ?_, (hg b κ).2.trans ?_, hs.trans ?_, hl.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hH _)) (Real.exp_pos _).le) hm
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBG' hH) (Real.exp_pos _).le) hm
    · exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBS' hm) hH)
        (hDcy rS hrS') (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBL' (Real.exp_pos _).le) hm
  · intro hSrc B hB hJH
    have hLR : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
    have hPow : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have hRM₃ : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      refine le_trans ?_ hRM
      nlinarith only [mul_nonneg hLR.le (sub_nonneg.mpr hPow), hLR]
    have hα₁' : α₁ ≤ 1 / (32 * (S.L : ℝ)) := by
      rw [hSL]
      exact (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ) ^ S.mM * α₀)).trans hSmP
    have hα : 32 * (S.L : ℝ) * α₁ ≤ 1 :=
      (mul_comm (32 * (S.L : ℝ)) α₁).le.trans ((le_div_iff₀ (mul_pos (by norm_num) hLR)).1 hα₁')
    have hF : 12 * (S.L : ℝ) * α₁ ≤ 1 := by linarith only [hα, mul_nonneg hLR.le hα₁]
    have hMod (j : Fin 4) : holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) z => J j z) ≤ B + m := by
      have h₁ := (retained_walk_holder_compare_truncD S G hWide hRM₃ U₀ hU₀ A hα₁ hα hA
        p hε₁ hm (J j) (hJ j) (fun z hz => hSrc j z (by unfold aB; exact_mod_cast hz))).1
      exact ((holderNorm_le_at_smaller_exponent V S.Lpos (S.toDomSeq.sc p.1)
        (min_le_left ε (1 / 2)) (J j)).trans h₁).trans
          (add_le_add (hJH j) (mul_le_of_le_one_left hm hF))
    have hmix := (hM' b d β le_rfl le_rfl p i κ ν J m (B + m) hm (add_nonneg hB hm) hJ hMod hSrc x).2
    refine hmix.trans ?_
    have hSrc' : (B + m) + m ≤ 2 * (B + m) := by linarith only [hB]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hDcy rM hrM') hBM) hSrc' (by positivity) (by positivity)).trans_eq (by ring)

end CoreLean.WalkLocal
