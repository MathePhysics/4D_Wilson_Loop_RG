import CoreLean.WalkVectorDirichletWideMixedGain
import CoreLean.WalkDirichletWideHolderCompare
import CoreLean.WalkDirichletHolderGlobalScale

/-! The mixed Green bound in the background-field Hölder norms. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SequenceOperators
  VecUnits Transports CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 4500000 in
-- The pointwise Green bound controls the two changes of transported norm.
/-- The mixed vector Green estimate on the canonical extension holds
in the local Hölder norms of the real background. The source exponent
exceeds the output exponent by ε, including at output exponent zero. -/
theorem retained_vector_walk_mixed_green_holder_background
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
                  (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U₀ (β + ε) (fun (_ : Unit) x => J i x) ≤ B) →
                  (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
                  let Jd := vectorSignedDiff d (a : ℂ) V ν J
                  let D₁ := vectorSignedDiff b (a : ℂ) V κ
                  Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U₀ β
                    (fun (_ : Unit) x => (ζ x : ℂ) • D₁ (G₀ ((Rc ^ n) Jd)) i x)) ∧
                  (holderNorm S.L (S.toDomSeq.sc y.1) U₀ β (fun (_ : Unit) x => (ζ x : ℂ) •
                    D₁ (cinv P Δ Jd) i x) ≤
                    C * (Z₀ + Zβ) * Real.exp (-(σ * dB S y p)) * (B + m)) ∧
                  Summable (fun n : ℕ => holderNorm S.L S.k U₀ β
                    (fun (_ : Unit) x => (ζ x : ℂ) • D₁ (G₀ ((Rc ^ n) Jd)) i x)) ∧
                  holderNorm S.L S.k U₀ β (fun (_ : Unit) x => (ζ x : ℂ) •
                    D₁ (cinv P Δ Jd) i x) ≤
                    (((S.L : ℝ) ^ S.k) / aB S y) ^ β *
                      (C * (Z₀ + Zβ) * Real.exp (-(σ * dB S y p)) * (B + m)) := by
  obtain ⟨mH, eH, mwH, hmH, hmwH, aH, σH, haH, hσH, hHolder⟩ :=
    retained_vector_walk_mixed_green_holder_gain G hGc hG hconn L hL
  obtain ⟨mP, eP, mwP, _, _, aP, σP, haP, hσP, hPointwise⟩ :=
    retained_vector_walk_mixed_green_pointwise G hGc hG hconn L hL
  let m₀ := max mH mP
  let e₀ := max eH eP
  let mw := max mwH mwP
  let aw := min aH (min aP (1 / (32 * (L : ℝ))))
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  let σ := min σH σP
  have hσ : 0 < σ := lt_min hσH hσP
  have hσH' : σ ≤ σH := min_le_left _ _
  have hσP' : σ ≤ σP := min_le_right _ _
  refine ⟨m₀, e₀, mw, hmH.trans (le_max_left _ _), hmwH.trans (le_max_left _ _),
    aw, σ, lt_min haH (lt_min haP (by positivity)), hσ, ?_⟩
  intro β₀ ε hβ₀ hβ₀' hε hε₁
  let lo := ε / 2
  let hi := max β₀ (1 / 2)
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hhi : hi < 1 := max_lt hβ₀' (by norm_num)
  obtain ⟨CH, hCH, hH⟩ := hHolder β₀ ε hβ₀ hβ₀' hε hε₁
  obtain ⟨CP, hCP, hP⟩ := hPointwise lo hi hlo hhi
  let K := 2 * CP * Real.exp (σ * (8 * L + 2))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let C := 2 * CH + 3 * K
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  have hSLpos : (0 : ℝ) < S.L := by rw [hSL]; exact hLr
  have hPow : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hRM₃ : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hSLpos.le (sub_nonneg.mpr hPow), hSLpos]
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    linarith only [hRM₃, hSLpos]
  have hSmallA : α₁ ≤ 1 / (32 * (S.L : ℝ)) := by
    have ht := hSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hSL]
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ) ^ S.mM * α₀)).trans ht
  have hα : 32 * (S.L : ℝ) * α₁ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 32 * (S.L : ℝ))).1 hSmallA
  have hαF : 12 * (S.L : ℝ) * α₁ ≤ 1 := by
    linarith only [hα, mul_nonneg hSLpos.le hα₁]
  obtain ⟨V, hV, hAgree, hHölder⟩ :=
    hH S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hm')
      ((le_max_left _ _).trans he₀) ((le_max_left _ _).trans hmw) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  obtain ⟨VP, hVP, _, _, hPw⟩ :=
    hP S hSL hM hR hme heM hTor he ((le_max_right _ _).trans hm')
      ((le_max_right _ _).trans he₀) ((le_max_right _ _).trans hmw) hRe hn hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  rw [hVP.trans hV.symm] at hPw
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro b d β hβ hβ₀'' hβε y p ζ Z₀ Zβ hZ₀ hZβ hζ i κ ν J m B hm hB hJ hJH hSrc
  have hJHV j : holderNorm S.L (S.toDomSeq.sc p.1) V (β + ε) (fun (_ : Unit) x => J j x) ≤
      B + m := by
    have hc := (retained_walk_holder_compare_truncD S G hW hRM₃ U₀ hU₀ A hα₁ hα hA
      p hβε hm (J j) (hJ j) (fun x hx => hSrc j x (by dsimp only [aB]; exact_mod_cast hx))).1
    rw [← hV] at hc
    exact hc.trans (add_le_add (hJH j) (mul_le_of_le_one_left hm hαF))
  let β' := max β lo
  have hβlo : lo ≤ β' := le_max_right _ _
  have hβhi : β' ≤ hi := max_le_max hβ₀'' (by dsimp only [lo]; linarith only [hε₁])
  have hβSource : β' ≤ β + ε := max_le (by linarith only [hε])
    (by dsimp only [lo]; linarith only [hβ, hε])
  have hJH' j := (walk_holder_le_of_le_exponent V (S.toDomSeq.sc p.1) hβSource (J j)).trans (hJHV j)
  have hPoint := hPw b d β' hβlo hβhi p i κ ν J m (B + m) hm (add_nonneg hB hm) hJ hJH' hSrc
  have hHold := hHölder b d β hβ hβ₀'' hβε y p ζ Z₀ Zβ hZ₀ hZβ hζ i κ ν
    J m (B + m) hm (add_nonneg hB hm) hJ hJHV hSrc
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
  have hUnit (μ x) : (U₀ μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hU₀ μ x)
  have hPath : VectorBlockTransports S U₀ y 2 := by
    intro z γ _ _ _ X
    rw [SupportCont.opNorm_Ad_unitary (hol_unitary U₀ hUnit γ)]
    linarith only [norm_nonneg X]
  have hSumLocal := block_cutoff_summable_of_pointwise S U₀ y (by linarith only [hβε, hε])
    hZ₀ hPath ζ hζ v (fun x => (hPoint x).1)
  refine ⟨hSumLocal, ?_⟩
  let f (x : Site (SequenceAverages.N0 S)) := (ζ x : ℂ) • D₁ (cinv P Δ Jd) i x
  let E := Real.exp (-(σ * dB S y p))
  let F₀ := K * Z₀ * E * (B + m)
  have hF₀ : 0 ≤ F₀ := by dsimp only [F₀, E]; positivity
  have hF (x) : ‖f x‖ ≤ F₀ := by
    by_cases hx : ζ x = 0
    · simp only [f, hx, Complex.ofReal_zero, zero_smul, norm_zero]
      exact hF₀
    have hNear : (Blocks.dinf x y.1 : ℝ) < aB S y := by
      dsimp only [aB]
      exact_mod_cast lt_of_not_ge (fun h => hx (hζ.supported x h))
    have hZ : S.dF y.1 x ≤ 8 * S.L := dF_cube_le S hRM₂ (by
      change (Blocks.dinf x y.1 : ℝ) < 2 * aB S y
      linarith only [hNear, aB_pos S y])
    have hZ' := (S.dF_triangle y.1 x (bc S.toDomSeq x)).trans (add_le_add hZ (dF_bc_le S x))
    have hDist : dB S y p ≤ S.dF (bc S.toDomSeq x) p.1 + (8 * S.L + 2) := by
      change S.dF y.1 p.1 ≤ _
      linarith only [S.dF_triangle y.1 (bc S.toDomSeq x) p.1, hZ']
    have hExp : Real.exp (-(σP * S.dF (bc S.toDomSeq x) p.1)) ≤ Real.exp (σ * (8 * S.L + 2)) * E := by
      dsimp only [E]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        have h1 := mul_le_mul_of_nonneg_left hDist hσ.le
        have h2 := mul_le_mul_of_nonneg_right hσP' (S.dF_nonneg (bc S.toDomSeq x) p.1)
        linarith only [h1, h2])
    have hAmp : (B + m) + m ≤ 2 * (B + m) := by linarith only [hB]
    dsimp only [f]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (hζ.norm_le x) (hPoint x).2 (norm_nonneg _) hZ₀).trans ?_
    have he := mul_le_mul
      (mul_le_mul_of_nonneg_left hExp hCP) hAmp (add_nonneg (add_nonneg hB hm) hm) (by positivity)
    exact (mul_le_mul_of_nonneg_left he hZ₀).trans_eq (by dsimp only [F₀, K]; rw [hSL]; ring)
  have hChange := (retained_walk_holder_compare_truncD S G hW hRM₃ U₀ hU₀ A hα₁ hα hA
    y (by linarith only [hβε, hε]) hF₀ f hF (fun x hx => by
      simp only [f, hζ.supported x hx, Complex.ofReal_zero, zero_smul])).2
  rw [← hV] at hChange
  have hLead : holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => f x) ≤
      2 * CH * (Z₀ + Zβ) * E * (B + m) := by
    have hExp : Real.exp (-(σH * dB S y p)) ≤ E :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hσH' (dB_nonneg S y p)))
    have hAmp : (B + m) + m ≤ 2 * (B + m) := by linarith only [hB]
    exact hHold.2.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hExp (mul_nonneg hCH (add_nonneg hZ₀ hZβ))) hAmp
      (add_nonneg (add_nonneg hB hm) hm) (by positivity)).trans_eq (by ring))
  have hLocal := hChange.trans (add_le_add hLead (mul_le_of_le_one_left hF₀ hαF))
  have hk : K * Z₀ ≤ K * (Z₀ + Zβ) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hZβ) hK
  have hE₀ : 0 ≤ E := (Real.exp_pos _).le
  have hFB : F₀ ≤ K * (Z₀ + Zβ) * E * (B + m) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hE₀) (add_nonneg hB hm)
  have hBnd : holderNorm S.L (S.toDomSeq.sc y.1) U₀ β (fun (_ : Unit) x => f x) + 2 * F₀ ≤
      C * (Z₀ + Zβ) * E * (B + m) := by
    refine (add_le_add hLocal le_rfl).trans ?_
    have he := add_le_add (add_le_add (le_refl (2 * CH * (Z₀ + Zβ) * E * (B + m))) hFB)
      (mul_le_mul_of_nonneg_left hFB (by norm_num : (0 : ℝ) ≤ 2))
    exact he.trans_eq (by dsimp only [C]; ring)
  refine ⟨(le_add_of_nonneg_right (by positivity : 0 ≤ 2 * F₀)).trans hBnd, ?_, ?_⟩
  · classical
    let Fv (n : ℕ) := Z₀ * ∑ z : Site (SequenceAverages.N0 S), ‖v n z‖
    have hFv : Summable Fv := (summable_sum fun x _ => (hPoint x).1).mul_left Z₀
    let Q := (((S.L : ℝ) ^ S.k) / aB S y) ^ β
    have hSum := (hSumLocal.add (hFv.mul_left 2)).mul_left Q
    refine Summable.of_nonneg_of_le (fun _ => holderNorm_nonneg) ?_ hSum
    intro n
    have hFv₀ : 0 ≤ Fv n := by dsimp only [Fv]; positivity
    have hvF (x) : ‖(ζ x : ℂ) • v n x‖ ≤ Fv n := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hζ.norm_le x) (Finset.single_le_sum (fun z _ => norm_nonneg (v n z))
        (Finset.mem_univ x)) (norm_nonneg _) hZ₀
    exact holderNorm_unitary_scale_upper U₀ hUnit S.Lpos hβ hFv₀
      (fun x => (ζ x : ℂ) • v n x) hvF
  · have hg := holderNorm_unitary_scale_upper (j := S.toDomSeq.sc y.1) (k := S.k)
      U₀ hUnit S.Lpos hβ hF₀ f hF
    exact hg.trans (mul_le_mul_of_nonneg_left hBnd (by positivity))

end WalkLocal
end CoreLean
