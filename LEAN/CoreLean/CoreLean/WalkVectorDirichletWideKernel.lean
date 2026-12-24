module

public import CoreLean.WalkDirichletRegularity
public import CoreLean.WalkBondAd
public import CoreLean.WalkVectorDirichletProjectionContribution

@[expose] public section

/-! Wide-field data for the retained vector walk kernels. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox SFLocal CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

-- The extension uses only the perturbation on the retained one-bond neighborhood.
/-- Wide-field regularity gives a bounded extension of the complex
configuration and a common smallness bound on every retained cube. -/
theorem retained_vector_walk_frame_of_boundary
    {S : SeqDom} (G : GaugeGroup N) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (hT : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hW : WideDom S (S.ef ⁻¹' ΩD))
    (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : LatticeKappa.IsGField G U₀)
    {α₀ α₁ a : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (ha : 0 < a)
    (hreg : (S.toDomSeq).RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD))
    (A : Form1 N (SequenceAverages.N0 S))
    (hAc : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC)
    (hA : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁)
    (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) :
    let C := 20 * (S.L : ℝ) ^ 3
    let a_w := min ((1 / 32) / C) (a / (18 * (S.L : ℝ) ^ 2 * C))
    let β₀ := 20 * (S.L : ℝ) ^ (S.mM + 3) * α₀
    let β₁ := (S.L : ℝ) ^ 2 * α₁
    (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
    ∃ V : Config N (SequenceAverages.N0 S),
      V = (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) ∧
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) ∧
      (∀ μ x, V μ x ∈ G.complexified) ∧
      (∀ μ x Z, ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
      0 ≤ β₀ ∧ 0 ≤ β₁ ∧ β₀ + β₁ ≤ 1 / 32 ∧ 18 * (S.L : ℝ) ^ 2 * (β₀ + β₁) ≤ a ∧
      ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
        SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V β₀ β₁ := by
  dsimp only
  intro hSmall
  let D := S.ef ⁻¹' ΩD
  let A₀ := truncD S D A
  let V : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • A₀ μ x) * U₀ μ x
  let L := (S.L : ℝ)
  let C := 20 * L ^ 3
  let a_w := min ((1 / 32) / C) (a / (18 * L ^ 2 * C))
  let β₀ := 20 * L ^ (S.mM + 3) * α₀
  let β₁ := L ^ 2 * α₁
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hC : 0 < C := by dsimp only [C, L]; have := S.Lpos; positivity
  have hC₁ : 1 ≤ C := by
    have h := one_le_pow₀ hL (n := 3)
    dsimp only [C]
    linarith only [h]
  have hReg := regCovField_truncD G hU₀ hα₁ hW hA
  have hA₀ (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : A₀ μ x ∈ G.lieC := by
    by_cases hx : x ∈ nearD S D
    · change truncD S D A μ x ∈ G.lieC
      rw [truncD_of_mem hx]
      exact hAc μ x hx
    · change truncD S D A μ x ∈ G.lieC
      rw [truncD_of_not_mem hx]
      exact CoreLean.GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hAgree (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ nearD S D) :
      U μ x = V μ x := by
    change U μ x = expU (Complex.I • truncD S D A μ x) * U₀ μ x
    rw [truncD_of_mem hx]
    exact hU μ x hx
  have hGroup (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : V μ x ∈ G.complexified := by
    exact G.complexified.mul_mem (Subgroup.subset_closure ⟨A₀ μ x, hA₀ μ x, rfl⟩)
      (AverageHolo.carrier_le_complexified G hGc hconn (hU₀ μ x))
  have hαsmall : α₁ ≤ 1 / 4 := by
    have h0 : 0 ≤ L ^ S.mM * α₀ := by positivity
    have h1 : α₁ ≤ a_w := by linarith only [hSmall, h0]
    have h2 : a_w ≤ (1 / 32) / C := min_le_left _ _
    have h3 := div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 32) hC₁
    linarith only [h1, h2, h3]
  have hAd (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (Z : Mat) :
      ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
    have hn : ‖A₀ μ x‖ ≤ α₁ := by
      have he := hReg.value 0 μ x (Set.mem_univ x)
        (by rw [S.Ω_zero]; exact Set.mem_univ _)
        (by rw [S.Ω_zero]; exact Set.mem_univ _)
      simpa only [pow_zero, one_mul] using he
    exact Ad_bond_le (G.unitary _ (hU₀ μ x)) (hn.trans hαsmall) Z
  have hβ₀ : 0 ≤ β₀ := by dsimp only [β₀]; positivity
  have hβ₁ : 0 ≤ β₁ := by dsimp only [β₁]; positivity
  have hβ : β₀ + β₁ ≤ C * a_w := by
    have hl := WalkConstants.walk_small_total L (L ^ S.mM) α₀ α₁ a_w hL (by positivity) hα₀ hα₁ hSmall
    have hb : 2 * (β₀ + β₁) ≤ 2 * (C * a_w) := by
      dsimp only [β₀, β₁, C]
      rw [pow_add]
      convert hl using 1 <;> ring
    linarith only [hb]
  have h1 : C * a_w ≤ 1 / 32 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_left _ _)
  have h2 : 18 * L ^ 2 * (C * a_w) ≤ a := by
    rw [← mul_assoc, mul_comm _ a_w]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨V, rfl, hAgree, hGroup, hAd, hβ₀, hβ₁, hβ.trans h1,
    (mul_le_mul_of_nonneg_left hβ (by positivity)).trans h2, ?_⟩
  intro q hq
  exact (walk_small_on_region hM hR hT hRM hα₀ hreg hA₀ hα₁
    (fun i μ x => hReg.value i μ x (Set.mem_univ x))
    (fun i μ ν x => hReg.difference i μ ν x (Set.mem_univ x) (Set.mem_univ _))
    V (fun _ _ => rfl) (inD_of_inDdir S hM hR hD hq)
    (dirichlet_walk_box_subset hM hR hD hW hq)).mono (tcube_mono S _ _ (by decide : 5 ≤ 9))

/-- Enlarging the two coefficients preserves the clipped vector
kernel estimates. -/
theorem clipped_vector_kernel_mono {T : SeqDom} {U : Config N (SequenceAverages.N0 T)}
    {P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))} {Bv Bg Bv' Bg' : ℝ}
    (hK : ClippedVectorKernel T U P Bv Bg) (hV : Bv ≤ Bv') (hG : Bg ≤ Bg') :
    ClippedVectorKernel T U P Bv' Bg' := by
  constructor
  · intro y y' z hy hy' hz J K F Γ hF hΓ hJs hKs hJb hKb
    refine (hK.values hy hy' hz hF hΓ hJs hKs hJb hKb).trans ?_
    gcongr
  · intro y y' z hy hy' hz J F hF hJs hJb ν
    refine (hK.gradient hy hy' hz hF hJs hJb ν).trans ?_
    have ha := (SequenceAverages.a0_pos T).le
    gcongr

set_option linter.constructorNameAsVariable false in
-- The quantified data type exceeds the constructor-name linter's own limit.
-- Bound the clip coefficients near zero on one reference sequence.
/-- The retained vector value and gradient kernels have coefficients
depending only on the group and block scale. The statement starts
from the wide-field regularity and perturbation conditions. -/
theorem retained_vector_walk_kernel_uniform_of_boundary
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a_w Bv Bg : ℝ, 0 < a_w ∧ 0 ≤ Bv ∧ 0 ≤ Bg ∧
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
                ∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
                  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
                  ClippedVectorKernel T V (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, le_rfl, 1, 0, 0, one_pos, le_rfl, le_rfl, fun S hS => (hex ⟨S, hS⟩).elim⟩
  obtain ⟨S₀, hS₀⟩ := hex
  obtain ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, hKernel⟩ :=
    clipped_cube_vector_estimates_of_agree G hGc hG hconn L hL
  -- The coefficient functions, with their defining equations.
  obtain ⟨αD, hαD⟩ : ∃ f : SeqDom → ℝ → ℝ,
      ∀ S t, f S t = cDec S N (dsf0 S) t (etaW S N KoW CW' t) Cₜ Koₜ (dsf1 S N) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ f : SeqDom → ℝ → ℝ, ∀ S t, f S t = CsV S N (dsf0 S) t (αD S t) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨cn, hcn⟩ : ∃ f : SeqDom → ℝ, ∀ S, f S = 864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ f : SeqDom → ℝ → ℝ, ∀ S t, f S t = Cv S (dsf1 S N) (cs S t) (cn S) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ f : SeqDom → ℝ → ℝ, ∀ S t, f S t = Cg S (dsf1 S N) (cs S t) (cn S) t :=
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
  have hCv : ContinuousAt (cv S₀) 0 := by
    rw [show cv S₀ = _ from funext (hcv S₀), show cn S₀ = _ from hcn S₀]
    dsimp only [Cv, C2, CTh]
    fun_prop
  have hCg : ContinuousAt (cg S₀) 0 := by
    rw [show cg S₀ = _ from funext (hcg S₀), show cn S₀ = _ from hcn S₀]
    dsimp only [Cg, Cd, C2, CTh]
    fun_prop
  let Bv := |cv S₀ 0| + 1
  let Bg := |cg S₀ 0| + 1
  have hv : cv S₀ 0 < Bv := by dsimp only [Bv]; linarith only [le_abs_self (cv S₀ 0)]
  have hg : cg S₀ 0 < Bg := by dsimp only [Bg]; linarith only [le_abs_self (cg S₀ 0)]
  have hh := (hCv.eventually_lt continuousAt_const hv).and (hCg.eventually_lt continuousAt_const hg)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hh
  let a' := min a (r / 2)
  have ha' : 0 < a' := lt_min ha (by positivity)
  let C := 20 * (L : ℝ) ^ 3
  let a_w := min ((1 / 32) / C) (a' / (18 * (L : ℝ) ^ 2 * C))
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨m₀, hm₀, a_w, Bv, Bg, lt_min (by dsimp only [C]; positivity) (by dsimp only [C]; positivity),
    by dsimp only [Bv]; positivity, by dsimp only [Bg]; positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hT he hm' hRe hRM ΩD hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hsmall
  have hSmall : (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤
      min ((1 / 32) / (20 * (S.L : ℝ) ^ 3))
        (a' / (18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ 3))) := by
    rw [hSL] at hsmall ⊢
    exact hsmall
  obtain ⟨V, hCanonical, hAgree, hGroup, hAd, hβ₀, hβ₁, hβ, hβ', hCubes⟩ :=
    retained_vector_walk_frame_of_boundary G hGc hconn hM hR hT hRM hD hW U₀ hU₀ hα₀ hα₁ ha'
      hreg A hAc hA U hU hSmall
  refine ⟨V, hCanonical, hAgree, hGroup, hAd, ?_⟩
  intro q hq
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let β₀ := 20 * (S.L : ℝ) ^ (S.mM + 3) * α₀
  let β₁ := (S.L : ℝ) ^ 2 * α₁
  let α := 18 * (S.L : ℝ) ^ 2 * (β₀ + β₁)
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hαa : α ≤ a := hβ'.trans (min_le_left _ _)
  have hαr : α < r := lt_of_le_of_lt (hβ'.trans (min_le_right _ _)) (by linarith only [hr])
  have hd : dist α 0 < r := by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hα]
  obtain ⟨hv', hg'⟩ := hball hd
  have hTS : T.L = S₀.L := hSL.trans hS₀.symm
  have hd₀ := dsf0_congr hTS
  have hd₁ := dsf1_congr hTS N
  have hCs' : cs T α = cs S₀ α := by
    simp only [hcs, hαD, CsV, cDec, Econj, etaW, epsQ, Kcomp, KDL, KPL, ScalarHyp.CPd, ScalarHyp.CPdA,
      ScalarHyp.CPdB1, ScalarHyp.CPdB2, ScalarHyp.CPdB3, ScalarHyp.CPdB4, CTd, CD, CPvU, ScalarHyp.CPg,
      CPk, Cg, Cd, Cv, C2, CTh, CF, Ksf, Ksfb, Csc, hd₀, hd₁, c1_congr hTS, thetaB_congr hTS, hTS]
  have hvEq : cv T α = cv S₀ α := by
    simp only [hcv, hcn, Cv, C2, CTh, CF, hCs', hd₁, hTS, c1_congr hTS]
  have hgEq : cg T α = cg S₀ α := by
    simp only [hcg, hcn, Cg, Cd, C2, CTh, CF, hCs', hd₁, hTS, c1_congr hTS]
  have hk := hKernel S hSL hM hR hme heM he hm' hRe hD hW V V (fun _ _ _ => rfl)
    β₀ β₁ hβ₀ hβ₁ hβ hαa q hq (hCubes q hq)
  let D := scalarCubeDir (S := S) hM hR hme heM hD q
  let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
  have hk₁ : ClippedVectorKernel T V P (cv T α) (cg T α) := by
    rw [hcv, hcg, hcs, hαD, hcn]
    exact hk
  have hv'' : cv T α ≤ Bv := (hvEq.trans_lt hv').le
  have hg'' : cg T α ≤ Bg := (hgEq.trans_lt hg').le
  have hk' := clipped_vector_kernel_mono hk₁ hv'' hg''
  dsimp only
  rw [vectorCubeGreen_active hM hR hme heM hD hG V q hq]
  exact hk'

end WalkLocal
end CoreLean
