module

public import CoreLean.WalkVectorDirichletWideKernel
public import CoreLean.SFGaugeTransfer

@[expose] public section

/-! Uniform physical local Green estimates from wide-field regularity. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SFBounds SmallFieldBlocks SmallFieldDecay SFLocal SFBox
  SequenceOperators SmallPlaquettes CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem hs_Ad_expU_bound {X : Mat} (hX : ‖X‖ ≤ 1 / 32) (Z : Mat) :
    hs (Ad (expU (Complex.I • X)) Z) ≤ 2 * hs Z := by
  calc
    _ = hs ((Ad (expU (Complex.I • X)) Z - Z) + Z) := by rw [sub_add_cancel]
    _ ≤ hs (Ad (expU (Complex.I • X)) Z - Z) + hs Z := hs_add_le _ _
    _ ≤ (6 * ‖X‖ + 1) * hs Z := by linarith only [hs_Ad_exp_sub_le hX Z]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hX]) (hs_nonneg _)

private theorem hs_Ad_bond_bound {U : Matˣ}
    (hU : (U : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {X : Mat} (hX : ‖X‖ ≤ 1 / 32) (Z : Mat) :
    hs (Ad (expU (Complex.I • X) * U) Z) ≤ 2 * hs Z ∧
      hs (Ad (expU (Complex.I • X) * U)⁻¹ Z) ≤ 2 * hs Z := by
  constructor
  · rw [Ad_mul]
    exact (hs_Ad_expU_bound hX (Ad U Z)).trans_eq (by rw [hs_Ad_unitary hU])
  · rw [mul_inv_rev, Ad_mul, hs_Ad_unitary (SupportCont.unitary_inv hU), expU_inv, ← smul_neg]
    exact hs_Ad_expU_bound (by rwa [norm_neg]) Z

/-- The canonical extension acts on the Hilbert–Schmidt norm with
factor at most two in both directions on each bond. -/
theorem retained_vector_hs_transport_truncD (S : SeqDom) (G : GaugeGroup N)
    {D : Set (Site (SequenceAverages.N0 S))} (hW : WideDom S D)
    (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : LatticeKappa.IsGField G U₀)
    (A : Form1 N (SequenceAverages.N0 S)) {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 32)
    (hA : RegCovFieldOn S (nearD S D) U₀ A α)
    (V : Config N (SequenceAverages.N0 S))
    (hV : V = fun μ x => expU (Complex.I • truncD S D A μ x) * U₀ μ x) :
    ∀ μ x (Z : Mat), hs (Ad (V μ x) Z) ≤ 2 * hs Z ∧ hs (Ad (V μ x)⁻¹ Z) ≤ 2 * hs Z := by
  intro μ x Z
  have hReg := regCovField_truncD G hU₀ hα₀ hW hA
  have hn := hReg.value 0 μ x (Set.mem_univ x)
    (by rw [S.Ω_zero]; exact Set.mem_univ _) (by rw [S.Ω_zero]; exact Set.mem_univ _)
  have hA₀ : ‖truncD S D A μ x‖ ≤ α := by simpa only [pow_zero, one_mul] using hn
  rw [hV]
  exact hs_Ad_bond_bound (G.unitary _ (hU₀ μ x)) (hA₀.trans hα) Z

private theorem clipped_vector_l2_coefficient_mono {T : SeqDom} {U : Config N (SequenceAverages.N0 T)}
    {P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))} {ρ C C' : ℝ}
    (h : ClippedVectorL2Kernel T U P ρ C) (hC : C ≤ C') :
    ClippedVectorL2Kernel T U P ρ C' := by
  intro y z hy hz a ha J K hJ hK ζ H hH hsupp hζ
  have hval := h hy hz a ha J K hJ hK ζ H hH hsupp hζ
  have ha₀ := SequenceAverages.a0_pos T
  constructor
  · refine hval.1.trans ?_
    gcongr
  · refine hval.2.trans ?_
    gcongr

set_option linter.constructorNameAsVariable false in
/-- The clipped local Green values and their first derivatives have
uniform physical Hilbert–Schmidt bounds under wide-field regularity,
also for divergence sources. -/
theorem retained_vector_walk_l2_kernel_of_boundary
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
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
                  ClippedVectorL2Kernel T V (vectorCubeGreen hM hR hme heM hD hG V q) ρ C := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, le_rfl, 1, 1, 0, one_pos, one_pos, le_rfl, fun S hS => (hex ⟨S, hS⟩).elim⟩
  obtain ⟨S₀, hS₀⟩ := hex
  obtain ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, hKernel⟩ :=
    clipped_cube_vector_l2_of_agree G hGc hG hconn L hL
  let ρ := dsf1 S₀ N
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
  let Bv := |cs S₀ 0| + 1
  have hSmallCs : cs S₀ 0 < Bv := by dsimp only [Bv]; linarith only [le_abs_self (cs S₀ 0)]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (hCs.eventually_lt continuousAt_const hSmallCs)
  let a' := min a (r / 2)
  have ha' : 0 < a' := lt_min ha (by positivity)
  let C := 20 * (L : ℝ) ^ 3
  let a_w := min ((1 / 32) / C) (a' / (18 * (L : ℝ) ^ 2 * C))
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨m₀, hm₀, a_w, ρ, Bv, lt_min (by dsimp only [C]; positivity) (by dsimp only [C]; positivity),
    dsf1_pos S₀ N, by dsimp only [Bv]; positivity, ?_⟩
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
  have hBv : cs S₀ α < Bv := hball hd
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
  have hk₁ : ClippedVectorL2Kernel T V P (dsf1 T N) (cs T α) := by
    rw [hcs, hαD]
    exact hKernel S hSL hM hR hme heM he hm' hRe hD hW V V (fun _ _ _ => rfl)
      β₀ β₁ hβ₀ hβ₁ hβ hαa q hq (hCubes q hq)
  have hk' : ClippedVectorL2Kernel T V P (dsf1 T N) Bv :=
    clipped_vector_l2_coefficient_mono hk₁ (hCs'.trans_lt hBv).le
  dsimp only
  rw [vectorCubeGreen_active hM hR hme heM hD hG V q hq]
  change ClippedVectorL2Kernel T V P (dsf1 S₀ N) Bv
  rw [← hd₁]
  exact hk'

end CoreLean.WalkLocal
