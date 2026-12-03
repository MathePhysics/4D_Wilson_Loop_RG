import CoreLean.WalkVectorDirichletLaplacianValue
import CoreLean.WalkVectorDirichletWideValueGradient

/-! The undifferentiated source to Laplacian Green estimate. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SequenceOperators
  CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
/-- With wide Dirichlet regularity, the Laplacian of the actual
vector Green operator has a weighted order-zero bound. -/
theorem retained_vector_walk_laplacian_of_boundary
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧
      ∃ a_w δ B : ℝ, 0 < a_w ∧ 0 < δ ∧ 0 ≤ B ∧
      ∀ S : SeqDom, S.L = L →
        ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
          {e m' : ℕ} (_hme : m' + 1 ≤ e) (_heM : e + 1 ≤ S.mM),
          10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
          21 * L ≤ S.L ^ (e - m') →
          (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
          21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (_hD : GridDirichlet S hM hR ΩD),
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
                let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
                  (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
                ∀ σ : ℝ, 0 ≤ σ → σ ≤ δ →
                  ∀ (p : Bp S) (J : Form1 N (SequenceAverages.N0 S)) (m : ℝ), 0 ≤ m →
                  (∀ j z, ‖J j z‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1))) →
                  ∀ i x, ‖Lap (a : ℂ) V (cinv (piF1 hG D) Δ J i) x‖ ≤
                    B * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  obtain ⟨mV, eV, mwV, hmV, hmwV, aV, δV, Bv, _, haV, hδV, hBv, _, hValue⟩ :=
    retained_vector_walk_value_and_gradient G hGc hG hconn L hL
  obtain ⟨mP, eP, mwP, _, _, aP, δP, _, _, bG, haP, hδP, _, _, hbG, hProject⟩ :=
    retained_vector_walk_projection_of_boundary G hGc hG hconn L hL
  obtain ⟨mE, _, aE, _, _, haE, _, _, hEllip⟩ :=
    retained_vector_walk_elliptic_data_of_boundary G hGc hG hconn L hL
  let ρ := δP / 16
  let δ := min δV (ρ / 8)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hδ : 0 < δ := lt_min hδV (by positivity)
  obtain ⟨R₀, c, _, hc, hSum⟩ := exists_vector_mixed_summation_threshold L hL hδ hδ
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mS, hmS⟩ := pow_unbounded_of_one_lt R₀ hL'
  let m₀ := max mV (max mP mE)
  let e₀ := max eV eP
  let mw := max mwV (max mwP mS)
  let aw := min aV (min aP aE)
  let l := (L : ℝ)
  let K := (60 + 252 * ((N : ℝ) * Real.sqrt N)) * (l / 96) * l ^ 2
  let Q := 192 * (N : ℝ) * (3 : ℝ) ^ 2 * l ^ 2
  let W := 16 * bG * l ^ 2 * c
  let B := max (36 * Real.exp (5 * δ) * Bv)
    (Real.sqrt N * (1 + ((K + Q) * Real.exp (δ * (16 * l + 4)) + W) * Bv))
  have hB : 0 ≤ B := (by positivity : 0 ≤ 36 * Real.exp (5 * δ) * Bv).trans (le_max_left _ _)
  refine ⟨m₀, e₀, mw, hmV.trans (le_max_left _ _), hmwV.trans (le_max_left _ _),
    aw, δ, B, lt_min haV (lt_min haP haE), hδ, hB, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' he₀ hmw hRe hn hRM ΩD hD hWide
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmall
  obtain ⟨V, hV, hAgree, hUnit, hGreen⟩ :=
    hValue S hSL hM hR hme heM hTor he ((le_max_left _ _).trans hm')
      ((le_max_left _ _).trans he₀) ((le_max_left _ _).trans hmw) hRe hn hRM hD hWide
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU (hSmall.trans (min_le_left _ _))
  obtain ⟨VP, hVP, _, _, _, _, _, hProj⟩ :=
    hProject S hSL hM hR hme heM hTor he ((le_max_left _ _).trans ((le_max_right _ _).trans hm'))
      ((le_max_right _ _).trans he₀) ((le_max_left _ _).trans ((le_max_right _ _).trans hmw))
      hRe hn hRM hD hWide U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans ((min_le_right aV (min aP aE)).trans (min_le_left aP aE)))
  obtain ⟨VE, hVE, _, hGroup, hAd, hEData⟩ :=
    hEllip S hSL hM hR hme heM hTor he ((le_max_right _ _).trans ((le_max_right _ _).trans hm'))
      hRe hRM hD hWide U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU
      (hSmall.trans ((min_le_right aV (min aP aE)).trans (min_le_right aP aE)))
  rw [hVP.trans hV.symm] at hProj
  rw [hVE.trans hV.symm] at hGroup hAd hEData
  refine ⟨V, hV, hAgree, ?_⟩
  dsimp only
  intro σ hσ hσδ p J m hm hJ i x
  let D := S.ef ⁻¹' ΩD
  let a := SequenceAverages.a0 S
  let P := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let v := cinv P Δ J
  let E := Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))
  change ‖Lap (a : ℂ) V (v i) x‖ ≤ B * E * m
  have hEm : 0 ≤ E * m := mul_nonneg (Real.exp_pos _).le hm
  have hv (j z) : ‖v j z‖ ≤ (Bv * m) * vectorBlockSpacing S z ^ 2 *
      Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) :=
    ((hGreen σ hσ (hσδ.trans (min_le_left _ _)) p J m hm hJ j z).2.1).trans_eq (by ring)
  have hvm : 0 ≤ Bv * m := mul_nonneg hBv hm
  have hLr : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hPow : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL₁
  have hRMS : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    le_trans (by nlinarith only [mul_nonneg hLr.le (sub_nonneg.mpr hPow), hLr]) hRM
  by_cases hx : x ∈ bondsOf D i
  swap
  · refine (exterior_vector_laplacian_weighted_le S V D hWide (by linarith) hσ hvm hAd p v hv i x hx).trans ?_
    have he := Real.exp_le_exp.mpr (show 5 * σ ≤ 5 * δ by linarith only [hσδ])
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : 0 ≤ (36 : ℝ))) hBv
    calc
      _ = (36 * Real.exp (5 * σ) * Bv) * (E * m) := by dsimp only [E]; ring
      _ ≤ B * (E * m) := mul_le_mul_of_nonneg_right (hh.trans (le_max_left _ _)) hEm
      _ = _ := by ring
  obtain ⟨q, hq, _, hxq, hSc⟩ := retained_curvature_observation_cube hM hR hme heM hD x hx.1
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  have hFine : 1 < SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]
    have hp := Nat.one_le_pow (S.mT + S.k) S.L S.Lpos
    omega
  have hCurv := vector_curvature_weighted_value_profile S hG V hFine hRMS
    (ω₂ := l / 96) (by positivity) hσ hvm hAd p v hv i x (fun μ ν y hy => by
      obtain ⟨_, _, _, _, _, _, _, _, _, hFirst, hSecond⟩ := hEData q hq
      have h1 := hFirst i μ ν x y hxq hy
      have h2 := hSecond i μ ν x y hxq hy
      change _ ≤ (1 / 96 : ℝ) * ((S.L : ℝ) ^ T.toDomSeq.sc x)⁻¹ at h1
      change _ ≤ ((S.L : ℝ) / 96) * (((S.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) ^ 2 at h2
      rw [hSc] at h1 h2
      have hinv := inv_le_one_of_one_le₀ (one_le_pow₀ hL₁ (n := S.toDomSeq.sc x))
      exact ⟨h1.trans (by linarith only [hinv]), by simpa only [hSL, l] using h2⟩)
  have hQat := retained_vector_qat_of_clipped hM hR hme heM hD (show 1 ≤ S.mM by omega)
    hWide hn V (fun q hq => (hEData q hq).2.2.2.2.2.2.1)
  have hQ := constraint_weighted_value_profile S V hRMS (by norm_num) hσ hvm hQat p v hv i x
  have hSize : R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hMp : 0 < (S.L : ℝ) ^ S.mM := pow_pos hLr _
    rw [Nat.cast_mul, Nat.cast_pow]
    refine hmS.le.trans (le_trans ?_ (le_mul_of_one_le_left hMp.le (by exact_mod_cast S.one_le_R)))
    rw [hSL]
    exact pow_le_pow_right₀ hL'.le ((le_max_right _ _).trans ((le_max_right _ _).trans hmw))
  have hδρ : δ ≤ ρ / 8 := min_le_right _ _
  have hε := (hSum S hSL hSize).1.2
  have hRate : σ + 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 2 := by
    norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num] at hε
    linarith only [hσδ, hδρ, hε, hρ]
  have hb : 0 ≤ (a ^ 2)⁻¹ * (4 * bG) := by positivity
  have hBB := vector_dirichletDP_BB_of_scalar hG S V D hbG (hProj q hq).2.2.2.1
  have hDP := vector_BB_order_minus_two_of_spacing_two (S := S) (vectorDirichletDP hG S V D)
    hb hσ hc hvm hRate ((hSum S hSL hSize).2 (ρ / 2) (by linarith only [hδρ, hρ]))
    hBB p v hv i x
  have hbEq : 4 * ((a ^ 2)⁻¹ * (4 * bG)) * a ^ 2 * (S.L : ℝ) ^ 2 * c = W := by
    have ha : a ≠ 0 := (SequenceAverages.a0_pos S).ne'
    rw [hSL]
    dsimp only [W, l]
    field_simp [ha]
    ring
  change ‖vectorDirichletDP hG S V D v i x‖ ≤
    (4 * ((a ^ 2)⁻¹ * (4 * bG)) * a ^ 2 * (S.L : ℝ) ^ 2 * c) * E * (Bv * m) at hDP
  rw [hbEq] at hDP
  have hI := retained_vector_laplacian_le S hG V hGroup D J v
    (P_cinv (piF1_idem hG D) J) (P_T_cinv (piF1_idem hG D) hUnit J) i x hx
  have hExp : Real.exp (σ * (16 * l + 4)) ≤ Real.exp (δ * (16 * l + 4)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσδ (by positivity))
  have hKQ : 0 ≤ K + Q := by dsimp only [K, Q]; positivity
  refine hI.trans ?_
  have hK' : ‖Kop (a : ℂ) V v i x‖ + ‖hessOp' (a : ℂ) hG V v i x‖ ≤
      K * Real.exp (σ * (16 * l + 4)) * E * (Bv * m) := by
    simpa only [hSL, K, l, mul_assoc] using hCurv
  have hQ' : ‖SequenceAverages.constraintOp S (fun _ => True) (fun Y => LogM (Y : Mat)) V 1 v i x‖ ≤
      Q * Real.exp (σ * (16 * l + 4)) * E * (Bv * m) := by
    simpa only [hSL, Q, l, mul_assoc] using hQ
  calc
    _ ≤ Real.sqrt N * ((1 + ((K + Q) * Real.exp (σ * (16 * l + 4)) + W) * Bv) * (E * m)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have hj : ‖J i x‖ ≤ m * E := hJ i x
      linarith only [hj, hK', hQ', hDP]
    _ ≤ Real.sqrt N * ((1 + ((K + Q) * Real.exp (δ * (16 * l + 4)) + W) * Bv) * (E * m)) := by
      have hh := mul_le_mul_of_nonneg_left hExp hKQ
      gcongr
    _ ≤ B * E * m := by
      rw [← mul_assoc, mul_assoc B E m]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hEm

end CoreLean.WalkLocal
