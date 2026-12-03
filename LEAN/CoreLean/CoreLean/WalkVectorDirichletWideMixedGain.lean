import CoreLean.WalkVectorDirichletWideMixedGreen
import CoreLean.WalkVectorDirichletWideMixedGreenPointwise
import CoreLean.WalkVectorDirichletMixedThreshold

/-! Mixed Hölder estimates of the retained vector Green series through exponent zero. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  VecUnits Transports CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
set_option maxHeartbeats 1600000 in
-- Each transported pair is dominated by a finite sum of the pointwise norms.
theorem block_cutoff_summable_of_pointwise (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (y : Bp S) {β Z₀ Zβ : ℝ}
    (hβ : β ≤ 1) (hZ₀ : 0 ≤ Z₀) (hPath : VectorBlockTransports S U y 2)
    (ζ : Site (SequenceAverages.N0 S) → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (v : ℕ → Site (SequenceAverages.N0 S) → Mat)
    (hv : ∀ x, Summable (fun n => ‖v n x‖)) :
    Summable (fun n => holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • v n x)) := by
  classical
  let a := aB S y
  have ha : 0 < a := aB_pos S y
  have hs : Summable (fun n : ℕ => ∑ x : Site (SequenceAverages.N0 S), ‖v n x‖) :=
    summable_sum fun x _ => hv x
  refine Summable.of_nonneg_of_le (fun _ => holderNorm_nonneg) ?_ (hs.mul_left (a * (3 * Z₀)))
  intro n
  let K := ∑ z : Site (SequenceAverages.N0 S), ‖v n z‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (holderNorm_le_iff (show 0 ≤ a * (3 * Z₀) * K by positivity)).2 ?_
  intro _ x x' γ hne hd hγ
  let t := (Blocks.d1 x x' : ℝ) / a
  have hd₁ : (1 : ℝ) ≤ Blocks.d1 x x' := by exact_mod_cast d1_pos hne
  have ht : 0 < t := div_pos (by linarith only [hd₁]) ha
  have ht₁ : t ≤ 1 := (div_le_one ha).2 (by dsimp only [a, aB]; exact_mod_cast hd)
  have hW : t ^ (-β) ≤ a := by
    calc
      _ ≤ t ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge ht ht₁ (neg_le_neg hβ)
      _ = a / (Blocks.d1 x x' : ℝ) := by rw [Real.rpow_neg ht.le, Real.rpow_one]; exact inv_div _ _
      _ ≤ _ := div_le_self ha.le hd₁
  have hP (z : Site (SequenceAverages.N0 S)) : ‖(ζ z : ℂ) • v n z‖ ≤ Z₀ * K := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hζ.norm_le z) (Finset.single_le_sum (fun t _ => norm_nonneg (v n t))
      (Finset.mem_univ z)) (norm_nonneg _) hZ₀
  have hTrans : ‖Ad (U.hol γ) ((ζ x' : ℂ) • v n x')‖ ≤ 2 * (Z₀ * K) := by
    by_cases hz : ζ x' = 0
    · simp only [hz, Complex.ofReal_zero, zero_smul]
      simp [Ad]
      positivity
    have he : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 :=
      lt_of_not_ge (fun he => hz (hζ.supported x' he))
    have hp : Blocks.dinf (pend x γ) y.1 < S.L ^ S.toDomSeq.sc y.1 := by rw [hγ.2.1]; exact he
    exact (hPath x γ (Or.inr hp) hγ.1 (hγ.2.2.trans_le hd) _).trans
      (mul_le_mul_of_nonneg_left (hP x') (by norm_num))
  change t ^ (-β) * ‖Ad (U.hol γ) ((ζ x' : ℂ) • v n x') - (ζ x : ℂ) • v n x‖ ≤ _
  have he := (norm_sub_le _ _).trans (add_le_add hTrans (hP x))
  exact (mul_le_mul hW he (norm_nonneg _) ha.le).trans_eq (by ring)

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5000000 in
-- The two Green estimates use the same extension by the explicit formula for it.
/-- The mixed retained Green estimate from wide-field regularity with
source exponent β + ε and output exponent β. It includes exponent zero
and one-site output blocks, with absolutely summable cutoff seminorms. -/
theorem retained_vector_walk_mixed_green_holder_gain
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w σ : ℝ, 0 < a_w ∧ 0 < σ ∧
      ∀ β₀ ε : ℝ, 0 ≤ β₀ → β₀ < 1 → 0 < ε → ε ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧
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
                ∀ (b d : Bool) (β : ℝ), 0 ≤ β → β ≤ β₀ → β + ε ≤ 1 → ∀ (y p : Bp S)
                  (ζ : Site (SequenceAverages.N0 S) → ℝ) (Z₀ Zβ : ℝ),
                  0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
                  ∀ (i κ ν : Fin 4) (J : Forms) (m B : ℝ), 0 ≤ m → 0 ≤ B →
                  (∀ i x, ‖J i x‖ ≤ m) →
                  (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) V (β + ε) (fun (_ : Unit) x => J i x) ≤ B) →
                  (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
                  let Jd := vectorSignedDiff d (a : ℂ) V ν J
                  let D₁ := vectorSignedDiff b (a : ℂ) V κ
                  Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) V β
                    (fun (_ : Unit) x => (ζ x : ℂ) • D₁ (G₀ ((Rc ^ n) Jd)) i x)) ∧
                  holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => (ζ x : ℂ) •
                    D₁ (cinv P Δ Jd) i x) ≤
                    C * (Z₀ + Zβ) * Real.exp (-(σ * dB S y p)) * (B + m) := by
  obtain ⟨mH, eH, mwH, hmH, hmwH, aH, σH, haH, hσH, hHolder⟩ :=
    retained_vector_walk_mixed_green_holder G hGc hG hconn L hL
  obtain ⟨mP, eP, mwP, _, _, aP, σP, haP, hσP, hPointwise⟩ :=
    retained_vector_walk_mixed_green_pointwise G hGc hG hconn L hL
  let m₀ := max mH mP
  let e₀ := max eH eP
  let mw := max mwH mwP
  let aw := min aH aP
  let σ := min σH σP
  have hσ : 0 < σ := lt_min hσH hσP
  have hσH' : σ ≤ σH := min_le_left _ _
  have hσP' : σ ≤ σP := min_le_right _ _
  refine ⟨m₀, e₀, mw, hmH.trans (le_max_left _ _), hmwH.trans (le_max_left _ _),
    aw, σ, lt_min haH haP, hσ, ?_⟩
  intro β₀ ε hβ₀ hβ₀' hε hε₁
  let lo := ε / 2
  let hi := max β₀ (1 / 2)
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hhi : hi < 1 := max_lt hβ₀' (by norm_num)
  obtain ⟨C₀, Cβ, hC₀, hCβ, hH⟩ := hHolder lo hi hlo hhi
  obtain ⟨CP, hCP, hP⟩ := hPointwise lo hi hlo hhi
  let C := (13 * (L : ℝ) + 1) * (C₀ + 4 * Cβ + CP * Real.exp (σ * (8 * L + 2))) *
    Real.exp (σ * (8 * L + 2))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  obtain ⟨V, hV, hAgree, hPath, hPw⟩ :=
    hP S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hm')
      ((le_max_right _ _).trans he₀) ((le_max_right _ _).trans hmw) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_right _ _))
  obtain ⟨VH, hVH, _, hHölder⟩ :=
    hH S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hm')
      ((le_max_left _ _).trans he₀) ((le_max_left _ _).trans hmw) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  rw [hVH.trans hV.symm] at hHölder
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro b d β hβ hβ₀'' hβε y p ζ Z₀ Zβ hZ₀ hZβ hζ i κ ν J m B hm hB hJ hJH hSrc
  let β' := max β lo
  have hββ' : β ≤ β' := le_max_left _ _
  have hβlo : lo ≤ β' := le_max_right _ _
  have hβhi : β' ≤ hi := max_le_max hβ₀'' (by dsimp only [lo]; linarith only [hε₁])
  have hβ' : β' ≤ 1 := hβhi.trans hhi.le
  have hβs : β' ≤ β + ε := max_le (by linarith only [hε])
    (by dsimp only [lo]; linarith only [hβ, hε])
  have hJH' i := (walk_holder_le_of_le_exponent V (S.toDomSeq.sc p.1) hβs (J i)).trans (hJH i)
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
  let Jd := vectorSignedDiff d (a : ℂ) V ν J
  let D₁ := vectorSignedDiff b (a : ℂ) V κ
  let v (n : ℕ) (z : Site (SequenceAverages.N0 S)) := D₁ (G₀ ((Rc ^ n) Jd)) i z
  let f (z : Site (SequenceAverages.N0 S)) := D₁ (cinv P Δ Jd) i z
  have hPoint := hPw b d β' hβlo hβhi p i κ ν J m B hm hB hJ hJH' hSrc
  refine ⟨block_cutoff_summable_of_pointwise S V y (hββ'.trans hβ') hZ₀ (hPath y) ζ hζ v
    (fun x => (hPoint x).1), ?_⟩
  have hRM' : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hM₁ : 1 ≤ S.mM := by have := heM; omega
    have hS₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hS := pow_le_pow_right₀ hS₁ hM₁
    rw [pow_one] at hS
    refine le_trans ?_ hRM
    have he := mul_le_mul_of_nonneg_left hS (show 0 ≤ 21 * (S.L : ℝ) by positivity)
    nlinarith only [he, sq_nonneg (S.L : ℝ)]
  have hTrans x x' (γ : List (Bond (SequenceAverages.N0 S)))
      (hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1) (hγ : IsShortest x x' γ)
      (hx : (Blocks.dinf x' y.1 : ℝ) < aB S y) : ‖Ad (V.hol γ) (f x')‖ ≤ 2 * ‖f x'‖ := by
    have hEnd : Blocks.dinf (pend x γ) y.1 < S.L ^ S.toDomSeq.sc y.1 := by
      rw [hγ.2.1]
      dsimp only [aB] at hx
      exact_mod_cast hx
    exact hPath y x γ (Or.inr hEnd) hγ.1 (hγ.2.2.trans_le hd) _
  let K := (C₀ + 4 * Cβ + CP * Real.exp (σ * (8 * S.L + 2))) * (B + m)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hStrong (z : Bp S) (w : Site (SequenceAverages.N0 S) → ℝ)
      (hw : BlockHolderCutoff S z β' w 1 4) :
      (1 ≤ S.toDomSeq.sc z.1 →
        holderNorm S.L (S.toDomSeq.sc z.1) V β' (fun (_ : Unit) x => (w x : ℂ) • f x) ≤
          K * Real.exp (-(σ * dB S z p))) ∧
      ∀ x, ‖(w x : ℂ) • f x‖ ≤ K * Real.exp (-(σ * dB S z p)) := by
    constructor
    · intro hz
      have he := (hHölder b d β' hβlo hβhi z p hz w 1 4 (by norm_num) (by norm_num) hw
        i κ ν J m B hm hB hJ hJH' hSrc).2
      have hExp : Real.exp (-(σH * dB S z p)) ≤ Real.exp (-(σ * dB S z p)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hσH' (dB_nonneg S z p)))
      refine he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity))
        (add_nonneg hB hm)).trans ?_)
      have hd : C₀ * 1 + Cβ * 4 ≤ C₀ + 4 * Cβ + CP * Real.exp (σ * (8 * S.L + 2)) := by
        linarith only [mul_nonneg hCP (Real.exp_pos (σ * (8 * S.L + 2))).le]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
        (add_nonneg hB hm)).trans_eq (by dsimp only [K]; ring)
    · intro x
      by_cases hx : w x = 0
      · simp only [hx, Complex.ofReal_zero, zero_smul, norm_zero]
        positivity
      have hNear : (Blocks.dinf x z.1 : ℝ) < aB S z := by
        dsimp only [aB]
        exact_mod_cast lt_of_not_ge (fun hn => hx (hw.supported x hn))
      have hDist : dB S z p ≤ S.dF (bc S.toDomSeq x) p.1 + (8 * S.L + 2) := by
        have hR : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
          have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
          nlinarith only [hRM', mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL), hL]
        have hZ : S.dF z.1 x ≤ 8 * S.L := dF_cube_le S hR (by
          change (Blocks.dinf x z.1 : ℝ) < 2 * aB S z
          linarith only [hNear, aB_pos S z])
        have hZ' := (S.dF_triangle z.1 x (bc S.toDomSeq x)).trans (add_le_add hZ (dF_bc_le S x))
        change S.dF z.1 p.1 ≤ _
        linarith only [S.dF_triangle z.1 (bc S.toDomSeq x) p.1, hZ']
      have hE : Real.exp (-(σP * S.dF (bc S.toDomSeq x) p.1)) ≤
          Real.exp (σ * (8 * S.L + 2)) * Real.exp (-(σ * dB S z p)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h₁ := mul_le_mul_of_nonneg_left hDist hσ.le
        have h₂ := mul_le_mul_of_nonneg_right hσP' (S.dF_nonneg (bc S.toDomSeq x) p.1)
        linarith only [h₁, h₂]
      have hW : ‖(w x : ℂ) • f x‖ ≤ ‖f x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw.norm_le x)
      have he := (hW.trans (hPoint x).2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hCP) (add_nonneg hB hm))
      refine he.trans ?_
      have hC : CP * Real.exp (σ * (8 * S.L + 2)) ≤
          C₀ + 4 * Cβ + CP * Real.exp (σ * (8 * S.L + 2)) := by linarith only [hC₀, hCβ]
      have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
        (Real.exp_pos (-(σ * dB S z p))).le) (add_nonneg hB hm)
      exact (le_of_eq (by ring)).trans (hf.trans_eq (by dsimp only [K]; ring))
  have hOut := block_holder_cutoff_weaken S V y p f hβ hββ' hβ' hK
    (by norm_num : (0 : ℝ) ≤ 2) hσ.le hRM' hTrans hStrong ζ hZ₀ hZβ hζ
  exact hOut.1.trans_eq (by dsimp only [C, K]; rw [hSL]; ring)

end WalkLocal
end CoreLean
