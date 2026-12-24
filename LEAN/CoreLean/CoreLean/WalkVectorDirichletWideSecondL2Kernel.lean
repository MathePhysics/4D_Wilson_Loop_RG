module

public import CoreLean.WalkVectorDirichletWideL2Kernel
public import CoreLean.WalkClippedVectorSignedSecondL2

@[expose] public section

/-! Uniform physical second-difference kernels on retained cubes. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SFBounds SmallFieldBlocks SmallFieldDecay SFLocal SFBox
  SequenceOperators SmallPlaquettes CompressedInverse VecUnits
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
/-- The actual clipped Green operator has the physical second-difference
block bound for each choice of signed stencils. -/
theorem retained_vector_walk_second_l2_kernel_of_boundary
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (b d : Bool)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a_w ρ C : ℝ, 0 < a_w ∧ 0 < ρ ∧ 0 ≤ C ∧
      ∀ S : SeqDom, S.L = L →
        ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
          {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
          10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → 21 * L ≤ S.L ^ (e - m') →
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
                (∀ μ x, V μ x ∈ G.complexified) ∧
                (∀ μ x Z, ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
                (∀ μ x Z, hs (Ad (V μ x) Z) ≤ 2 * hs Z ∧ hs (Ad (V μ x)⁻¹ Z) ≤ 2 * hs Z) ∧
                ∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
                  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
                  ClippedVectorSignedSecondL2Kernel T V
                    (vectorCubeGreen hM hR hme heM hD hG V q) b d ρ C := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, le_rfl, 1, 1, 0, one_pos, one_pos, le_rfl, fun S hS => (hex ⟨S, hS⟩).elim⟩
  obtain ⟨S₀, hS₀⟩ := hex
  let C_N (T : SeqDom) := 864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8
  let coeff (T : SeqDom) (C : ℝ) :=
    if b && d then 2 * K2L T (dsf1 T N) C (C_N T) else 2 * K2Lb T (dsf1 T N) C (C_N T)
  have hGiven :
        ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a KoW CW' Koₜ Cₜ : ℝ, 0 < a ∧
          ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
            {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
            21 * L ≤ S.L ^ (e - m') →
            ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
              WideDom S (S.ef ⁻¹' ΩD) →
              ∀ (U V : Config N (SequenceAverages.N0 S)),
                (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
                (∀ μ x Z, hs (Ad (U μ x) Z) ≤ 2 * hs Z) →
              ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
                α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
                ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
                  SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
                  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
                  let D := scalarCubeDir (S := S) hM hR hme heM hD q
                  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
                  let ρ := dsf1 T N
                  let Cs := CsV T N (dsf0 T) α
                    (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ ρ)
                  let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
                    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
                  ClippedVectorSignedSecondL2Kernel T U P b d (7 / 8 * ρ) (coeff T Cs) := by
    by_cases hF : b = true ∧ d = true
    · rcases hF with ⟨rfl, rfl⟩
      obtain ⟨m, hm, a, Ko, C, Ko', C', ha, hK⟩ :=
        clipped_cube_vector_second_l2_of_agree G hGc hG hconn L hL
      exact ⟨m, hm, a, Ko, C, Ko', C', ha, hK⟩
    · obtain ⟨m, hm, a, Ko, C, Ko', C', ha, hK⟩ :=
        clipped_cube_vector_signed_second_l2_of_agree G hGc b d hF hG hconn L hL
      refine ⟨m, hm, a, Ko, C, Ko', C', ha, ?_⟩
      have hSign : (b && d) = false := by revert hF; cases b <;> cases d <;> decide
      intro S hSL hM hR e m' hme heM he hm' hRe ΩD hD hW U V hUV hLink
        α₀ α₁ hα₀ hα₁ hα hsmall q hq hFrame
      have h := hK S hSL hM hR hme heM he hm' hRe hD hW U V hUV hLink
        α₀ α₁ hα₀ hα₁ hα hsmall q hq hFrame
      intro T D α ρ Cs P
      have e : coeff T Cs = 2 * K2Lb T ρ Cs (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) := by
        simp only [coeff, hSign, Bool.false_eq_true, ite_false, C_N]
        rfl
      rw [e]
      exact h
  obtain ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, hKernel⟩ := hGiven
  let ρ := 7 / 8 * dsf1 S₀ N
  have hρ : 0 < ρ := mul_pos (by norm_num) (dsf1_pos S₀ N)
  -- The coefficient functions, with their defining equations.
  obtain ⟨αD, hαD⟩ : ∃ f : SeqDom → ℝ → ℝ,
      ∀ S t, f S t = cDec S N (dsf0 S) t (etaW S N KoW CW' t) Cₜ Koₜ (dsf1 S N) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ f : SeqDom → ℝ → ℝ, ∀ S t, f S t = CsV S N (dsf0 S) t (αD S t) :=
    ⟨_, fun _ _ => rfl⟩
  have hD₀ : 0 < αD S₀ 0 := by
    have ht := Tsf_pos S₀
    have he := Econj_zero_le S₀ N Cₜ Koₜ
    rw [hαD]
    dsimp only [cDec]
    rw [etaW_zero]
    unfold Tsf at he ht
    linarith only [he, ht]
  have hD : Continuous (αD S₀) := by
    rw [show αD S₀ = _ from funext (hαD S₀)]
    exact cDec_continuous S₀ N (dsf0 S₀) (dsf1 S₀ N) KoW CW' Cₜ Koₜ
  have hI := hD.continuousAt.inv₀ hD₀.ne'
  have hPg : Continuous (fun t : ℝ => ScalarHyp.CPg S₀ N (dsf0 S₀) t) := by
    unfold ScalarHyp.CPg Cg
    fun_prop
  have hCs : ContinuousAt (cs S₀) 0 := by
    rw [show cs S₀ = _ from funext (hcs S₀)]
    dsimp only [CsV]
    exact ((continuousAt_const.mul hI).add continuousAt_const).add (continuousAt_const.mul hPg.continuousAt)
  let K (T : SeqDom) (t : ℝ) := coeff T (cs T t)
  have hK : ContinuousAt (K S₀) 0 := by
    dsimp only [K, coeff, K2L, K2Lb, Kdd, KddSh, K2b]
    cases b <;> cases d <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_true, ite_false] <;>
      fun_prop
  let Bv := |K S₀ 0| + 1
  have hKbound : K S₀ 0 < Bv := by dsimp only [Bv]; linarith only [le_abs_self (K S₀ 0)]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_lt continuousAt_const hKbound)
  let a' := min a (r / 2)
  have ha' : 0 < a' := lt_min ha (by positivity)
  let C := 20 * (L : ℝ) ^ 3
  let a_w := min ((1 / 32) / C) (a' / (18 * (L : ℝ) ^ 2 * C))
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨m₀, hm₀, a_w, ρ, Bv, lt_min (by dsimp only [C]; positivity) (by dsimp only [C]; positivity),
    hρ, by dsimp only [Bv]; positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hT he hm' hRe hRM ΩD hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hsmall
  have hSmall : (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤
      min ((1 / 32) / (20 * (S.L : ℝ) ^ 3))
        (a' / (18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ 3))) := by
    rw [hSL] at hsmall ⊢
    exact hsmall
  obtain ⟨V, hCanonical, hAgree, hGroup, hAd, hβ₀, hβ₁, hβ, hβ', hCubes⟩ :=
    retained_vector_walk_frame_of_boundary G hGc hconn hM hR hT hRM hD hW U₀ hU₀ hα₀ hα₁ ha'
      hreg A hAc hA U hU hSmall
  have hαSmall : α₁ ≤ 1 / 32 := by
    have hC₁ : 1 ≤ 20 * (S.L : ℝ) ^ 3 :=
      le_trans (by norm_num : (1 : ℝ) ≤ 20)
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by exact_mod_cast S.Lpos)))
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ) ^ S.mM * α₀)).trans
      ((hSmall.trans (min_le_left _ _)).trans (div_le_self (by norm_num) hC₁))
  have hHS := retained_vector_hs_transport_truncD S G hW U₀ hU₀ A hα₁ hαSmall hA V hCanonical
  refine ⟨V, hCanonical, hAgree, hGroup, hAd, hHS, ?_⟩
  intro q hq
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let β₀ := 20 * (S.L : ℝ) ^ (S.mM + 3) * α₀
  let β₁ := (S.L : ℝ) ^ 2 * α₁
  let α := 18 * (S.L : ℝ) ^ 2 * (β₀ + β₁)
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hαa : α ≤ a := hβ'.trans (min_le_left _ _)
  have hαr : α < r := lt_of_le_of_lt (hβ'.trans (min_le_right _ _)) (by linarith only [hr])
  have hd : dist α 0 < r := by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hα]
  have hBv : K S₀ α < Bv := hball hd
  have hTS : T.L = S₀.L := hSL.trans hS₀.symm
  have hd₀ := dsf0_congr hTS
  have hd₁ := dsf1_congr hTS N
  have hCs' : cs T α = cs S₀ α := by
    simp only [hcs, hαD, CsV, cDec, Econj, etaW, epsQ, Kcomp, KDL, KPL, ScalarHyp.CPd, ScalarHyp.CPdA,
      ScalarHyp.CPdB1, ScalarHyp.CPdB2, ScalarHyp.CPdB3, ScalarHyp.CPdB4, CTd, CD, CPvU, ScalarHyp.CPg,
      CPk, Cg, Cd, Cv, C2, CTh, CF, Ksf, Ksfb, Csc, hd₀, hd₁, c1_congr hTS, thetaB_congr hTS, hTS]
  let D := scalarCubeDir (S := S) hM hR hme heM hD q
  let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
  have hK' : K T α = K S₀ α := by
    simp only [K, coeff, K2L, K2Lb, Kdd, KddSh, K2b, CF, hCs', C_N, hd₁, hTS, c1_congr hTS]
  have hk : ClippedVectorSignedSecondL2Kernel T V P b d (7 / 8 * dsf1 T N) (K T α) := by
    dsimp only [K]
    rw [hcs, hαD]
    exact hKernel S hSL hM hR hme heM he hm' hRe hD hW V V (fun _ _ _ => rfl)
      (fun μ x Z => (hHS μ x Z).1) β₀ β₁ hβ₀ hβ₁ hβ hαa q hq (hCubes q hq)
  dsimp only
  rw [vectorCubeGreen_active hM hR hme heM hD hG V q hq]
  change ClippedVectorSignedSecondL2Kernel T V P b d (7 / 8 * dsf1 S₀ N) Bv
  rw [← hd₁]
  intro y p κ ν J hJ
  exact (hk y p κ ν J hJ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hK'.trans_lt hBv).le (Real.exp_pos _).le) (n2_nonneg _))

end CoreLean.WalkLocal
