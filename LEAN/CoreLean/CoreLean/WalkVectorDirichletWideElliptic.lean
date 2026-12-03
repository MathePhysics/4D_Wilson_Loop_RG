import CoreLean.WalkVectorDirichletWideUnits
import CoreLean.WalkDirichletEllipticInputs

/-! Uniform retained-cube operator data from the wide-field hypotheses. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SmallFieldDecay SFBounds SFBox SFLocal CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 7600000 in
-- The quantified regional data exceed the constructor-name linter's limit.
/-- Uniform retained elliptic data under the wide-field hypotheses.
The constraint row has constant three and the local retained
curvature is bounded at the physical layer scale. -/
theorem retained_vector_walk_elliptic_data_of_boundary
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
              let α := 18 * (S.L : ℝ) ^ 2 *
                (20 * (S.L : ℝ) ^ (S.mM + 3) * α₀ + (S.L : ℝ) ^ 2 * α₁)
              ∃ V : Config N (SequenceAverages.N0 S),
                V = (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) ∧
                (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) ∧
                (∀ μ x, V μ x ∈ G.complexified) ∧
                (∀ μ x Z, ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
                ∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
                  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
                  let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
                  let P := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 Dq
                  let Q := Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) V
                  let Qs := QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) V
                  let Δ := DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 Dq
                    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
                  ClippedVectorKernel T V (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg ∧
                    IsUnit (ckern (piB T hG Dq) (Mop P Q Qs)) ∧
                    IsUnit (ckern (piF1 hG Dq) Δ) ∧
                    0 ≤ α ∧ α ≤ 1 / 512 ∧ 10 * α * (T.L : ℝ) ≤ 1 / 48 ∧
                    (∀ (f : Form1 N (SequenceAverages.N0 T)) (w : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
                      w ∈ QB T → ‖Qat T V f w‖ ≤ 3 * (((T.L : ℝ) ^ w.1) ^ 4)⁻¹ *
                        ∑ b ∈ Bq T w.1 w.2.1 w.2.2, ‖f b.2 b.1‖) ∧
                    (∃ X : Form1 N (SequenceAverages.N0 T),
                      ∃ g : Site (SequenceAverages.N0 T) → Matˣ, WideDom T Dq ∧ RegFieldOn T Dq X α ∧
                        (∀ z, (g z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
                        (∀ μ z, z ∈ nearD T Dq → V μ z = (cfgX X).gauge g μ z)) ∧
                    (∀ (κ μ ν : Fin 4) (x y : Site (SequenceAverages.N0 T)), x ∈ Dq →
                      x + unit _ κ ∈ Dq → Contains μ ν y κ x →
                      ‖((plaq V μ ν y : Matˣ) : Mat) - 1‖ ≤
                        (1 / 48 : ℝ) * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) ∧
                    (∀ (κ μ ν : Fin 4) (x y : Site (SequenceAverages.N0 T)), x ∈ Dq →
                      Contains μ ν y κ x → ‖((plaq V μ ν y : Matˣ) : Mat) - 1‖ ≤
                        (1 / 96 : ℝ) * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) ∧
                    (∀ (κ μ ν : Fin 4) (x y : Site (SequenceAverages.N0 T)), x ∈ Dq →
                      Contains μ ν y κ x → ‖((plaq V μ ν y : Matˣ) : Mat) - 1‖ ≤
                        ((T.L : ℝ) / 96) * (((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) ^ 2) := by
  obtain ⟨m₀, hm₀, aBase, Bv, Bg, haBase, hBv, hBg, hBase⟩ :=
    retained_vector_walk_kernel_and_units_of_boundary G hGc hG hconn L hL
  obtain ⟨c, Ko, C, hc, hKo, hC, hQat⟩ :=
    Qat_dirichlet_bound_of_agree ((L - 1) / 2) (by omega) G hGc
  let l := (L : ℝ)
  have hl : 0 < l := by dsimp only [l]; exact_mod_cast (show 0 < L by omega)
  let a := min (1 / 512) (min (1 / (960 * l))
    (min (c / (l * max 1 Ko)) (Real.log 2 / (4 * l ^ 4 * max 1 (C * Ko)))))
  have hKo₁ : (0 : ℝ) < max 1 Ko := zero_lt_one.trans_le (le_max_left _ _)
  have hCK : (0 : ℝ) < max 1 (C * Ko) := zero_lt_one.trans_le (le_max_left _ _)
  have ha : 0 < a := by
    dsimp only [a]
    exact lt_min (by norm_num) (lt_min (by positivity)
      (lt_min (by positivity) (div_pos (Real.log_pos one_lt_two) (by positivity))))
  let F := 20 * l ^ 3
  let aE := min ((1 / 32) / F) (a / (18 * l ^ 2 * F))
  have haE : 0 < aE := by dsimp only [aE, F]; exact lt_min (by positivity) (by positivity)
  refine ⟨m₀, hm₀, min aBase aE, Bv, Bg, lt_min haBase haE, hBv, hBg, ?_⟩
  intro S hSL hM hR e m' hme heM hT he hm' hRe hRM ΩD hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  obtain ⟨V, hCanonical, hAgree, hGroup, hAd, hLocal⟩ :=
    hBase S hSL hM hR hme heM hT he hm' hRe hRM hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans (min_le_left _ _))
  have hSmallE : (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤
      min ((1 / 32) / (20 * (S.L : ℝ) ^ 3))
        (a / (18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ 3))) := by
    have h := hSmall.trans (min_le_right _ _)
    rw [hSL] at h ⊢
    exact h
  obtain ⟨W, _, hAgreeW, _, _, hβ₀, hβ₁, hβ, hβ', hCubes⟩ :=
    retained_vector_walk_frame_of_boundary G hGc hconn hM hR hT hRM hD hW U₀ hU₀ hα₀ hα₁ ha
      hreg A hAc hA U hU hSmallE
  let β₀ := 20 * (S.L : ℝ) ^ (S.mM + 3) * α₀
  let β₁ := (S.L : ℝ) ^ 2 * α₁
  let α := 18 * (S.L : ℝ) ^ 2 * (β₀ + β₁)
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hαa : α ≤ a := hβ'
  have hα512 : α ≤ 1 / 512 := hαa.trans (min_le_left _ _)
  have hαL : 10 * α * l ≤ 1 / 96 := by
    have he := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h := (le_div_iff₀ (by positivity : 0 < 960 * l)).1 he
    linarith only [h]
  have hαc : α * (l * max 1 Ko) ≤ c := by
    have he := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact (le_div_iff₀ (by positivity : 0 < l * max 1 Ko)).1 he
  have hαe : α * (4 * l ^ 4 * max 1 (C * Ko)) ≤ Real.log 2 := by
    have he := hαa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (le_div_iff₀ (by positivity : 0 < 4 * l ^ 4 * max 1 (C * Ko))).1 he
  have hVV : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → V μ x = W μ x :=
    fun μ x hx => (hAgree μ x hx).symm.trans (hAgreeW μ x hx)
  refine ⟨V, hCanonical, hAgree, hGroup, hAd, ?_⟩
  dsimp only
  intro q hq
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
  have hTL : T.L = L := hSL
  have hTr : 21 * L ≤ T.R := hRe
  have hRM₂ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h : 2 * T.L ≤ T.R := by omega
    exact_mod_cast h.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hn := hn_of_mM T (show 2 ≤ T.mM from hm₀.trans hm')
  obtain ⟨hWide, X, g, hg, _, hReg, hEq⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hW he hq V W hVV hβ₀
      hβ₁ hβ (hCubes q hq)
  have hgU (z : Site (SequenceAverages.N0 T)) : (g z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hg z)
  have hTG : SequenceAverages.hS T = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hTL]
  have hSmall (x : ℝ) (hx : x ≤ max 1 Ko) : x * (α * l) ≤ c := by
    exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ α * l)).trans (le_trans (le_of_eq (by ring)) hαc)
  have hExp : Real.exp (4 * l ^ 3 * C * (Ko * (α * l))) - 1 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 (C * Ko))
      (by positivity : 0 ≤ α * (4 * l ^ 4))
    have he : 4 * l ^ 3 * C * (Ko * (α * l)) ≤ Real.log 2 := by nlinarith only [h, hαe]
    have he' := Real.exp_le_exp.mpr he
    rw [Real.exp_log (by norm_num : 0 < (2 : ℝ))] at he'
    linarith only [he']
  have hαcT : α * (T.L : ℝ) ≤ c := by
    rw [hTL]
    have hf := hSmall 1 (le_max_left _ _)
    rw [one_mul] at hf
    exact hf
  have hKoT : Ko * (α * (T.L : ℝ)) ≤ c := by
    rw [hTL]
    exact hSmall Ko (le_max_right _ _)
  have hExpT : Real.exp (4 * (T.L : ℝ) ^ 3 * C * (Ko * (α * (T.L : ℝ)))) - 1 ≤ 1 := by
    rw [hTL]
    exact hExp
  have hαLT : 10 * α * (T.L : ℝ) ≤ 1 / 96 := by rw [hTL]; exact hαL
  have hAt := hQat T hTG hRM₂ hn hWide (α := α) hReg hα hαcT hKoT hExpT g hgU V hEq
  have hLoc := hLocal q hq
  have hCurv (κ μ ν : Fin 4) (x y : Site (SequenceAverages.N0 T)) (hx : x ∈ Dq)
      (hContains : Contains μ ν y κ x) :
      ‖((plaq V μ ν y : Matˣ) : Mat) - 1‖ ≤ (1 / 96 : ℝ) * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹ ∧
      ‖((plaq V μ ν y : Matˣ) : Mat) - 1‖ ≤
        ((T.L : ℝ) / 96) * (((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) ^ 2 := by
    have hc := dirichlet_plaquette_curvature_pair_bound T G hRM₂ hWide (α := α)
      hReg hα hα512 V g hgU hEq hx hContains
    have h₂ : 10 * α * (T.L : ℝ) ^ 2 ≤ (T.L : ℝ) / 96 := by
      nlinarith only [mul_le_mul_of_nonneg_right hαLT (Nat.cast_nonneg T.L : 0 ≤ (T.L : ℝ))]
    exact ⟨hc.1.trans (mul_le_mul_of_nonneg_right hαLT (by positivity)),
      hc.2.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))⟩
  refine ⟨hLoc.1, hLoc.2.1, hLoc.2.2, hα, hα512, hαLT.trans (by norm_num), hAt,
    ⟨X, g, hWide, hReg, hgU, hEq⟩, ?_, (fun κ μ ν x y hx h => (hCurv κ μ ν x y hx h).1),
    (fun κ μ ν x y hx h => (hCurv κ μ ν x y hx h).2)⟩
  intro κ μ ν x y hx _ hContains
  exact (hCurv κ μ ν x y hx hContains).1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

set_option maxHeartbeats 3600000 in
theorem retained_curvature_observation_cube
    {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ ΩD) :
    ∃ (q : (WalkBridge.toScales S hM hR).Idx)
      (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      dist (S.ef x) (cubeC (S := S) hM hR (q := q)) < 2 / 3 * sM S q.1 ∧
      x ∈ scalarCubeDir (S := S) hM hR hme heM hD q ∧
      T.toDomSeq.sc x = S.toDomSeq.sc x := by
  classical
  have hq₀ : ∃ q : (WalkBridge.toScales S hM hR).Idx, hWDir S hM hR hD q x ≠ 0 := by
    by_contra hn
    push Not at hn
    have he := hWDir_sum S hM hR hD hx
    simp [hn] at he
  obtain ⟨q, hq₀⟩ := hq₀
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra he
    exact hq₀ (by simp [hWDir, Domains.hpu, he])
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
  let s := sM S q.1
  let c := cubeC (S := S) hM hR (q := q)
  have hs : 0 < s := sM_pos (S := S) q.1
  have hNear : dist (S.ef x) c < 2 / 3 * s :=
    dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hq₀)
  have hr : 2 * s ≤ (cubeLoc hM hR hme heM (r := 0) hqt).ρ 0 := by
    have hh : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ j ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k j :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (Lattices.sp_pos S.Lpos j).le)
    change 2 * s ≤ (5 + (0 : ℕ) : ℝ) * s +
      2 * ((S.L ^ e : ℕ) : ℝ) * ∑ j ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k j
    norm_num only [Nat.cast_zero, add_zero]
    linarith only [hs, hh]
  have hxq : x ∈ Dq := by
    dsimp only [Dq, scalarCubeDir]
    rw [dite_eq_left hq]
    exact ⟨hx, (show dist (S.ef x) c ≤ 2 * s by linarith only [hNear, hs]).trans hr⟩
  have hSc := sc_near_eq hM hR hqt hme heM (show dist (S.ef x) c ≤ 3 * s by linarith only [hNear, hs])
  exact ⟨q, hq, hNear, hxq, hSc⟩

/-- The clipped curvature at observation sites transfers to the
original lattice with the original block scale. -/
theorem retained_vector_global_curvature_at_site
    {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) {ω : ℝ}
    (hLocal : ∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (κ μ ν : Fin 4) (x y : Site (SequenceAverages.N0 T)), x ∈ Dq →
        Contains μ ν y κ x → ‖((plaq U μ ν y : Matˣ) : Mat) - 1‖ ≤ ω * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹)
    (κ μ ν : Fin 4) (x y : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ ΩD)
    (hc : Contains μ ν y κ x) :
    ‖((plaq U μ ν y : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ S.toDomSeq.sc x)⁻¹ := by
  obtain ⟨q, hq, _, hxq, hSc⟩ := retained_curvature_observation_cube hM hR hme heM hD x hx
  have h := hLocal q hq κ μ ν x y hxq hc
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  change ‖((plaq U μ ν y : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ T.toDomSeq.sc x)⁻¹ at h
  rwa [hSc] at h

set_option maxHeartbeats 5900000 in
-- The nonzero cutoff supplies a retained cube containing the observation bond.
/-- The local retained curvature bounds give the original-lattice
bound on every retained observation bond. They also give the bound
at the output scale of any retained cube. -/
theorem retained_vector_global_curvature
    {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) {ω : ℝ} (hω : 0 ≤ ω)
    (hLocal : ∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (κ μ ν : Fin 4) (x y : Site (SequenceAverages.N0 T)), x ∈ Dq →
        x + unit _ κ ∈ Dq → Contains μ ν y κ x →
        ‖((plaq U μ ν y : Matˣ) : Mat) - 1‖ ≤ ω * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹)
    (κ μ ν : Fin 4) (x y : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∈ ΩD) (hx' : S.ef (x + unit _ κ) ∈ ΩD) (hc : Contains μ ν y κ x) :
    ‖((plaq U μ ν y : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ S.toDomSeq.sc x)⁻¹ ∧
      ∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
        let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
        ‖((plaq U μ ν y : Matˣ) : Mat) - 1‖ ≤ ω * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹ := by
  classical
  obtain ⟨q, hq, hNear, hxq, hSc⟩ := retained_curvature_observation_cube hM hR hme heM hD x hx
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
  let s := sM S q.1
  let c := cubeC (S := S) hM hR (q := q)
  have hs : 0 < s := sM_pos (S := S) q.1
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hη : eta S.L S.k ≤ s := by
    have hk := one_le_pow₀ hL (n := S.mM + (q.1 : ℕ))
    dsimp only [s, sM, Lattices.sp]
    rw [Nat.cast_pow, ← mul_assoc, ← pow_add]
    exact le_mul_of_one_le_left (eta_pos (k := S.k) S.Lpos).le hk
  have hNext : dist (S.ef (x + unit _ κ)) c ≤ 2 * s := by
    have he : dist (S.ef (x + unit _ κ)) (S.ef x) ≤ eta S.L S.k := by
      rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
      have hh : (Blocks.dinf (x + unit _ κ) x : ℝ) ≤ 1 := by exact_mod_cast dinf_add_unit x κ
      exact (mul_le_mul_of_nonneg_right hh (eta_pos (k := S.k) S.Lpos).le).trans_eq (one_mul _)
    have ht := dist_triangle (S.ef (x + unit _ κ)) (S.ef x) c
    linarith only [he, ht, hNear, hη, hs]
  have hr : 2 * s ≤ (cubeLoc hM hR hme heM (r := 0) hqt).ρ 0 := by
    have hh : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ j ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k j :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (Lattices.sp_pos S.Lpos j).le)
    change 2 * s ≤ (5 + (0 : ℕ) : ℝ) * s +
      2 * ((S.L ^ e : ℕ) : ℝ) * ∑ j ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k j
    norm_num only [Nat.cast_zero, add_zero]
    linarith only [hs, hh]
  have hxq' : x + unit _ κ ∈ Dq := by
    dsimp only [Dq, scalarCubeDir]
    rw [dite_eq_left hq]
    exact ⟨hx', hNext.trans hr⟩
  have h := hLocal q hq κ μ ν x y hxq hxq' hc
  have he : ‖((plaq U μ ν y : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ S.toDomSeq.sc x)⁻¹ := by
    change ‖((plaq U μ ν y : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ T.toDomSeq.sc x)⁻¹ at h
    rw [hSc] at h
    exact h
  refine ⟨he, ?_⟩
  intro q hq
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  have hSc : T.toDomSeq.sc x ≤ S.toDomSeq.sc x := by
    exact (S.toDomSeq.mem_iff _ _).1
      (Ωl_subset hM hR hme heM hqt (r := 0) (by norm_num) _ (T.toDomSeq.mem_sc x))
  have hPow : (S.L : ℝ) ^ T.toDomSeq.sc x ≤ (S.L : ℝ) ^ S.toDomSeq.sc x := pow_le_pow_right₀ hL hSc
  change _ ≤ ω * ((S.L : ℝ) ^ T.toDomSeq.sc x)⁻¹
  exact he.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (by positivity) _) hPow) hω)


set_option maxRecDepth 4400 in
set_option maxHeartbeats 3300000 in
/-- The given averaging derivative has the clipped-box bound. A
positive-scale averaging bond belongs to the local sequence of a cube
containing either of its ends on that layer. -/
theorem retained_vector_qat_of_clipped
    {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hM₀ : 1 ≤ S.mM) (hW : WideDom S (S.ef ⁻¹' ΩD))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S))
    (hLocal : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ (F : Form1 N (SequenceAverages.N0 T)) (w : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
        w ∈ QB T → ‖Qat T U F w‖ ≤ 3 * (((T.L : ℝ) ^ w.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq T w.1 w.2.1 w.2.2, ‖F b.2 b.1‖)
    (F : Form1 N (SequenceAverages.N0 S)) (w : ℕ × Site (SequenceAverages.N0 S) × Fin 4) (hw : w ∈ QB S) :
    ‖Qat S U F w‖ ≤ 3 * (((S.L : ℝ) ^ w.1) ^ 4)⁻¹ *
      ∑ b ∈ Bq S w.1 w.2.1 w.2.2, ‖F b.2 b.1‖ := by
  classical
  obtain ⟨j, y, μ⟩ := w
  have hRow := hw
  simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, true_and] at hRow
  obtain ⟨hjk, hlat, hLayer⟩ := hRow
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h0 : Qat S U F (0, y, μ) = Qat S RelativeAverage.oneC F (0, y, μ) := by
      rw [Qat_eq S U F hlat, Qat_eq S RelativeAverage.oneC F hlat]
      rfl
    rw [h0]
    exact (Qat_one_le S F hw hn).trans (by gcongr; norm_num)
  let y' := ynext S j y μ
  have hEnd : S.bend j (S.ef y) μ = S.ef y' := by
    dsimp only [y']
    rw [ef_ynext]
    rfl
  obtain ⟨z, hz, hzΩ, hzNot⟩ : ∃ z : Site (SequenceAverages.N0 S), (z = y ∨ z = y') ∧
      S.ef z ∈ S.Ω j ∧ S.ef z ∉ S.Ω (j + 1) := by
    rcases hLayer.2.1 with hy | hy'
    · exact ⟨y, Or.inl rfl, hy, hLayer.2.2.1⟩
    · rw [hEnd] at hy'
      exact ⟨y', Or.inr rfl, hy', fun he => hLayer.2.2.2 (hEnd ▸ he)⟩
  have hzScale : S.toDomSeq.sc z = j := by
    have h1 := (S.toDomSeq.mem_iff z j).1 (S.mem_toDomSeq_Ω.mpr hzΩ)
    have h2 : ¬ j + 1 ≤ S.toDomSeq.sc z := fun he =>
      hzNot (S.mem_toDomSeq_Ω.mp ((S.toDomSeq.mem_iff z (j + 1)).2 he))
    omega
  have hzD : S.ef z ∈ ΩD := (hW.hwide z (S.Ω_anti hj hzΩ)).1
  obtain ⟨q, hq, hNear, _, _⟩ := retained_curvature_observation_cube hM hR hme heM hD z hzD
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let s := sM S q.1
  let C := cubeC (S := S) hM hR (q := q)
  have hs : 0 < s := sM_pos (S := S) q.1
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hNearZ : dist (S.ef z) C ≤ 10 * s := by
    change dist (S.ef z) C < 2 / 3 * s at hNear
    linarith only [hNear, hs]
  have hjq : j ≤ (q.1 : ℕ) + 1 := by
    rw [← hzScale]
    exact sc_le_of_near hM hR hqt hNearZ
  have hStep : dist (S.ef y) (S.ef y') ≤ s := by
    rw [← hEnd]
    have hPow : (S.L : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
      simpa only [pow_one] using pow_le_pow_right₀ hL₁ hM₀
    calc
      _ ≤ sp S.L S.k j := S.dist_bend j _ μ
      _ ≤ sp S.L S.k ((q.1 : ℕ) + 1) := S.sp_mono hjq
      _ = (S.L : ℝ) * sp S.L S.k q.1 := by simp only [sp, pow_succ]; ring
      _ ≤ s := by
        dsimp only [s, sM]
        rw [Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right hPow (Lattices.sp_pos S.Lpos _).le
  have hNearPair : dist (S.ef y) C ≤ 3 * s ∧ dist (S.ef y') C ≤ 3 * s := by
    change dist (S.ef z) C < 2 / 3 * s at hNear
    rcases hz with hz | hz
    · rw [hz] at hNear
      have hd := dist_triangle (S.ef y') (S.ef y) C
      rw [dist_comm (S.ef y') (S.ef y)] at hd
      exact ⟨by linarith only [hNear, hs], by linarith only [hNear, hs, hd, hStep]⟩
    · rw [hz] at hNear
      have hd := dist_triangle (S.ef y) (S.ef y') C
      exact ⟨by linarith only [hNear, hs, hd, hStep], by linarith only [hNear, hs]⟩
  have hΩ (x : Site (SequenceAverages.N0 S)) (hx : dist (S.ef x) C ≤ 3 * s) (i : ℕ) :
      T.ef x ∈ T.Ω i ↔ S.ef x ∈ S.Ω i := by
    have hSc : T.toDomSeq.sc x = S.toDomSeq.sc x := sc_near_eq hM hR hqt hme heM hx
    constructor
    · intro h
      have hi := (T.toDomSeq.mem_iff x i).1 (T.mem_toDomSeq_Ω.mpr h)
      rw [hSc] at hi
      exact S.mem_toDomSeq_Ω.mp ((S.toDomSeq.mem_iff x i).2 hi)
    · intro h
      have hi := (S.toDomSeq.mem_iff x i).1 (S.mem_toDomSeq_Ω.mpr h)
      exact T.mem_toDomSeq_Ω.mp ((T.toDomSeq.mem_iff x i).2 (by rw [hSc]; exact hi))
  have hEndT : T.bend j (T.ef y) μ = T.ef y' := hEnd
  have hwT : (j, y, μ) ∈ QB T := by
    unfold QB
    refine Finset.mem_filter.mpr ⟨?_, hlat, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hjk.1,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    change T.IsLayerBond j (T.ef y) μ
    unfold SeqDom.IsLayerBond
    rw [hEndT]
    refine ⟨hLayer.1, ?_, ?_, ?_⟩
    · refine Or.imp (hΩ y hNearPair.1 j).mpr (hΩ y' hNearPair.2 j).mpr ?_
      rw [← hEnd]
      exact hLayer.2.1
    · exact fun h => hLayer.2.2.1 ((hΩ y hNearPair.1 (j + 1)).mp h)
    · intro h
      apply hLayer.2.2.2
      rw [hEnd]
      exact (hΩ y' hNearPair.2 (j + 1)).mp h
  exact hLocal q hq F (j, y, μ) hwT

end WalkLocal
end CoreLean
