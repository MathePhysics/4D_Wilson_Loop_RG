module

public import CoreLean.PropagatorsCorGaugeTrivialProjection

@[expose] public section

/-! The physical scalar pointwise estimates at a gauge-trivial background. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFBox SFLocal SequenceAverages SequenceOperators SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Site[" T "]" => Site (SequenceAverages.N0 T)
local notation "Form[" T "]" => Site[T] → Mat
local notation "oneC" => RelativeAverage.oneC (N := N)
-- Rescale the small-field estimates and treat the exterior Laplacian by its stencil.
/-- The gauge-trivial scalar bounds of clause (iv), including the
Laplacian at exterior sites and either sign of the source divergence. -/
theorem scalar_propagator_pointwise_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r B₀ : ℝ, 0 < αmax ∧ 0 < r ∧ 0 ≤ B₀ ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let V := AverageHolo.moveC ((oneC).gauge u) (truncD S (S.ef ⁻¹' ΩD) A)
        let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
        ∀ (y p : Bp S) (x : Site[S]), x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 →
          ∀ M : ℝ, 0 ≤ M →
          let E := B₀ * Real.exp (-(r * dB S y p))
          let s := a0 S * aB S y
          (∀ f : Form[S], (∀ z, ‖f z‖ ≤ M) →
            (∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f z = 0) →
            ‖F f x‖ ≤ E * (s ^ 2 * M) ∧
            (∀ b κ, ‖physicalScalarDifference S V b κ (F f) x‖ ≤ E * (s * M)) ∧
            ‖Lap (a0 S : ℂ) V (F f) x‖ ≤ E * M) ∧
          (∀ (b : Bool) (f : Fin 4 → Form[S]), (∀ ν z, ‖f ν z‖ ≤ M) →
            (∀ ν z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f ν z = 0) →
            ‖F (physicalScalarDivergence S V b f) x‖ ≤ E * (s * M)) := by
  have hN := NeZero.pos N
  have hL := R.three_le_L
  obtain ⟨mV, hmV, cV, hcV, hV⟩ := Gp_values_sfG G hGc hG hN hconn R.L hL
  obtain ⟨mG, _, cG, hcG, hGf⟩ := Gp_gradient_sfG G hGc hG hN hconn R.L hL
  obtain ⟨mB, _, cB, hcB, hGb⟩ := Gp_Dbw_sfG G hGc hG hN hconn R.L hL
  obtain ⟨mF, _, cF, hcF, hSf⟩ := Gp_grad_sfG G hGc hG hN hconn R.L hL
  obtain ⟨mS, _, cS, hcS, hSb⟩ := Gp_Dstar_sfG G hGc hG hN hconn R.L hL
  obtain ⟨mD, _, cD, hcD, hLap⟩ := Gp_lap_sfG G hGc hG hN hconn R.L hL
  let m := max mV (max mG (max mB (max mF (max mS mD))))
  let c := min (1 / 4) (min cV (min cG (min cB (min cF (min cS cD)))))
  have hc : 0 < c := lt_min (by norm_num) (lt_min hcV (lt_min hcG (lt_min hcB (lt_min hcF (lt_min hcS hcD)))))
  let r := (7 / 8 : ℝ) * dsf0 R
  have hr : 0 < r := mul_pos (by norm_num) (dsf0_pos R)
  let nv := Cv R (dsf0 R) (Csc R N) (4 * N * (R.L : ℝ) ^ 4)
  let ng := Cg R (dsf0 R) (Csc R N) (4 * N * (R.L : ℝ) ^ 4) c
  let nb := 2 * (R.L : ℝ) * Real.exp (r * (R.L + 4)) * ng
  let nf := 8 * Real.exp (r * (R.L + 2)) * nv
  let nd := CDel R (dsf0 R) (Csc R N) (4 * N * (R.L : ℝ) ^ 4)
  let K := max 0 (max nv (max ng (max nb (max nf nd))))
  let C := Real.sqrt N * K
  let B₀ := 4 * (2 * Real.exp (r * R.L) + 1) * C
  have hK : 0 ≤ K := le_max_left _ _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hB₀ : C ≤ B₀ := by
    apply le_mul_of_one_le_left hC
    have h := (Real.exp_pos (r * R.L)).le
    linarith
  refine ⟨m, hmV.trans (le_max_left _ _), c / (R.L : ℝ) ^ 2, r, B₀, div_pos hc (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _),
    hr, hC.trans hB₀, ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA V F
  obtain ⟨hmV, hmG, hmB, hmF, hmS, hmD⟩ :
      mV ≤ S.mM ∧ mG ≤ S.mM ∧ mB ≤ S.mM ∧ mF ≤ S.mM ∧ mS ≤ S.mM ∧ mD ≤ S.mM := by
    simpa only [m, max_le_iff] using hm
  have hcV' : c ≤ cV := (min_le_right _ _).trans (min_le_left _ _)
  have hcG' : c ≤ cG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcB' : c ≤ cB := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcF' : c ≤ cF := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hcS' : c ≤ cS := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hcD' : c ≤ cD := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  let D := S.ef ⁻¹' ΩD
  let X := truncD S D (AdF1 (fun x => (u x)⁻¹) A)
  let v (x : Site[S]) := (u x)⁻¹
  let a := a0 S
  obtain ⟨hX, hXc, hCfg⟩ := gauge_trivial_relative_field G hGc hG hconn D u hu A hα hAc hA
  have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)).mp hSmall
  have hXc' : RegFieldOn S D X c := ⟨fun j x i hx h₀ h₁ =>
      (hX.hA j x i hx h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity)),
    fun j x i k hx hx' h₀ h₁ =>
      (hX.hdA j x i k hx hx' h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity))⟩
  have hValue := @hV S hSL hmV hR X c D hWide.hwide hXc' hc.le hcV' hXc u hu
  have hForward := @hGf S hSL hmG hR X c D hWide.hwide hXc' hc.le hcG' hXc u hu
  have hBackward := @hGb S hSL hmB hR X c D hWide.hwide hXc' hc.le hcB' hXc u hu
  have hSourceF := @hSf S hSL hmF hR X c D hWide.hwide hXc' hc.le hcF' hXc u hu
  have hSourceB := @hSb S hSL hmS hR X c D hWide.hwide hXc' hc.le hcS' hXc u hu
  have hLapInside := @hLap S hSL hmD hR X c D hWide.hwide hXc' hc.le hcD' hXc u hu
  rw [hCfg] at hValue hForward hBackward hSourceF hSourceB hLapInside
  have hv : Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) = nv := by
    simp only [nv, Cv, Csc, C2, CTh, CF, dsf0_congr hSL, c1_congr hSL, hSL]
  have hg : Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) c = ng := by
    simp only [ng, Cg, Cd, Csc, C2, CTh, CF, dsf0_congr hSL, c1_congr hSL, hSL]
  have hd : CDel S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) = nd := by
    simp only [nd, CDel, Csc, C2, CTh, CF, dsf0_congr hSL, c1_congr hSL, hSL]
  have hr' : 7 / 8 * dsf0 S = r := by rw [dsf0_congr hSL]
  have hUnit (z : Site[S]) : ((u z : Matˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (hu z)
  have hPull (f : Form[S]) (z : Site[S]) : ‖AdF0 v f z‖ = ‖f z‖ :=
    SupportCont.opNorm_Ad_unitary (G.unitary _ (G.carrier.inv_mem (hu z))) _
  have hLift (P : Mat) (k w : ℝ) (hk : k ≤ K) (hw : 0 ≤ w) (hp : hs P ≤ k * w) :
      ‖P‖ ≤ C * w := by
    refine (opNorm_le_sqrt_mul_hs P).trans
      ((mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_right hk hw)) (Real.sqrt_nonneg _)).trans_eq ?_)
    dsimp only [C]
    ring
  have hKv : nv ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKg : ng ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKb : nb ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hKf : nf ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))))
  have hKd : nd ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))))
  have hPoint (y p : Bp S) (x : Site[S]) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1)
      (f : Form[S]) (M : ℝ) (hM : 0 ≤ M) (hfM : ∀ z, ‖f z‖ ≤ M)
      (hf : ∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f z = 0) :
      let E := Real.exp (-(r * dB S y p))
      let s := a * aB S y
      ‖F f x‖ ≤ C * (s ^ 2 * E * M) ∧
      (∀ b κ, ‖physicalScalarDifference S V b κ (F f) x‖ ≤ C * (s * E * M)) ∧
      (x ∈ D → ‖Lap (a : ℂ) V (F f) x‖ ≤ C * (E * M)) := by
    intro E s
    have hf0 (z) (hz : z ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : AdF0 v f z = 0 := by
      change Ad (v z) (f z) = 0
      rw [hf z hz]
      simp [Ad]
    have hfM' (z) : hs (AdF0 v f z) ≤ M :=
      (hs_le_opNorm hN _).trans ((hPull f z).le.trans (hfM z))
    have hInv : AdF0 u (AdF0 v f) = f := AdF0_inv u f
    have hy : 0 ≤ s := mul_nonneg (a0_pos S).le (aB_pos S y).le
    have H₀ := hValue y.2 p.2 hx hM hf0 hfM'
    rw [hInv, hv, hr'] at H₀
    refine ⟨hLift _ _ _ hKv (by positivity) (H₀.trans_eq ?_), ?_, ?_⟩
    · dsimp only [E, s, a, dB, aB]
      rw [pow_mul, mul_pow]
      ring
    · intro b κ
      have hp : 0 ≤ s * E * M := mul_nonneg (mul_nonneg hy (Real.exp_pos _).le) hM
      rw [physicalScalarDifference_apply]
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        have h := hBackward y.2 p.2 hx hM hf0 hfM' κ
        rw [hInv, hg, hr', hSL] at h
        exact hLift _ _ _ hKb hp (h.trans_eq (by dsimp only [nb, E, s, a, aB, dB]; rw [hSL]; ring))
      · simp only [ite_true]
        have h := hForward y.2 p.2 hx hM hf0 hfM' κ
        rw [hInv, hg, hr'] at h
        exact hLift _ _ _ hKg hp (h.trans_eq (by dsimp only [E, s, a, aB, dB]; ring))
    · intro hxD
      have h := hLapInside y.2 p.2 hx hxD hM hf0 hfM'
      rw [hInv, hd, hr'] at h
      exact hLift _ _ _ hKd (by positivity) (h.trans_eq (by dsimp only [E, dB]; ring))
  have hAd (i : Fin 4) (z : Site[S]) (Z : Mat) : ‖Ad (V i z)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
    have hquarter : α ≤ 1 / 4 := by
      refine hSmall.trans ((div_le_self hc.le (one_le_pow₀ ?_)).trans (min_le_left _ _))
      exact_mod_cast (show 1 ≤ R.L by omega)
    have ha (i : Fin 4) (z : Site[S]) : ‖truncD S D A i z‖ ≤ 1 / 4 := by
      by_cases hz : z ∈ nearD S D
      · rw [truncD_of_mem hz]
        have h0 (q : Site[S]) : S.ef q ∈ S.Ω 0 := by rw [S.Ω_zero]; trivial
        have h := hA.value 0 i z hz (h0 _) (h0 _)
        simpa only [pow_zero, one_mul] using h.trans hquarter
      · rw [truncD_of_not_mem hz, norm_zero]
        norm_num
    have hUnitary : (((oneC).gauge u) i z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      apply G.unitary
      change u z * oneC i z * (u (z + unit _ i))⁻¹ ∈ G.carrier
      simp only [RelativeAverage.oneC, mul_one]
      exact G.carrier.mul_mem (hu z) (G.carrier.inv_mem (hu _))
    exact (Ad_bond_le hUnitary (ha i z) Z).2
  have hRM : 1 ≤ S.R * S.L ^ S.mM := Nat.mul_pos S.one_le_R (pow_pos S.Lpos _)
  intro y p x hx M hM E s
  constructor
  · intro f hfM hf
    obtain ⟨h₀, h₁, h₂⟩ := hPoint y p x hx f M hM hfM hf
    refine ⟨h₀.trans ?_, fun b κ => (h₁ b κ).trans ?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_right hB₀
        (show 0 ≤ s ^ 2 * Real.exp (-(r * dB S y p)) * M by positivity)
      exact h.trans_eq (by dsimp only [E]; ring)
    · have hw : 0 ≤ s * Real.exp (-(r * dB S y p)) * M :=
        mul_nonneg (mul_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) (Real.exp_pos _).le) hM
      exact (mul_le_mul_of_nonneg_right hB₀ hw).trans_eq (by dsimp only [E, s, a]; ring)
    · by_cases hxD : x ∈ D
      · exact (h₂ hxD).trans ((mul_le_mul_of_nonneg_right hB₀
          (mul_nonneg (Real.exp_pos _).le hM)).trans_eq (by dsimp only [E]; ring))
      · have hFine (z : Site[S]) (hz : Blocks.dinf x z ≤ 1) : S.toDomSeq.sc z = 0 := by
          by_contra hh
          have hz₁ : S.ef z ∈ S.Ω 1 := S.toDomSeq.Ω_anti (by omega) (S.ef_mem_sc z)
          exact hxD (hWide x z hz₁ (by have := S.three_le_L; omega))
        have hxb : bc S.toDomSeq x = x := by
          unfold bc
          rw [hFine x (by rw [dinf_self'' S]; omega), S.toDomSeq_L, cen_zero]
        have hyx : y.1 = x := (bc_of_mem_blk S.toDomSeq y.2 hx).symm.trans hxb
        have hGradAt (z : Site[S]) (hz : Blocks.dinf x z ≤ 1) (i : Fin 4) :
            ‖Dfw (a : ℂ) V i (F f) z‖ ≤ C * (a * Real.exp (-(r * S.dF z p.1)) * M) := by
          let q : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
          have hq : q.1 = z := by
            dsimp only [q, bc]
            rw [hFine z hz, S.toDomSeq_L, cen_zero]
          have h := (hPoint q p z (mem_blk_bc S z) f M hM hfM hf).2.1 true i
          rw [physicalScalarDifference_apply] at h
          simpa only [if_true, aB, hq, hFine z hz, pow_zero, mul_one, dB] using h
        have hExp (i : Fin 4) : Real.exp (-(r * S.dF (x - unit _ i) p.1)) ≤
            Real.exp (r * R.L) * Real.exp (-(r * dB S y p)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hstep := (dF_unit_le S hRM x i).2
          rw [hSL] at hstep
          have htri := S.dF_triangle x (x - unit _ i) p.1
          have h := mul_le_mul_of_nonneg_left
            (htri.trans (add_le_add hstep (le_refl (S.dF (x - unit _ i) p.1)))) hr.le
          dsimp only [dB]
          rw [hyx]
          nlinarith only [h]
        change ‖∑ i : Fin 4, Dbw (a : ℂ) V i (Dfw (a : ℂ) V i (F f)) x‖ ≤ _
        refine (norm_four_sum_le _ (C := (2 * Real.exp (r * R.L) + 1) * C *
          Real.exp (-(r * dB S y p)) * M) (fun i => ?_)).trans_eq (by dsimp only [B₀, E]; ring)
        let w := Dfw (a : ℂ) V i (F f)
        have hinc : Blocks.dinf x (x - unit _ i) ≤ 1 := by
          have h := dinf_add_unit' S (x - unit _ i) i
          rwa [sub_add_cancel] at h
        have hAt : ‖w x‖ ≤ C * (a * Real.exp (-(r * dB S y p)) * M) := by
          simpa only [w, dB, hyx] using hGradAt x (by rw [dinf_self'' S]; omega) i
        have hPrev : ‖w (x - unit _ i)‖ ≤
            C * (a * (Real.exp (r * R.L) * Real.exp (-(r * dB S y p))) * M) := by
          have ha : 0 ≤ a := (a0_pos S).le
          exact (hGradAt (x - unit _ i) hinc i).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hExp i) ha) hM) hC)
        change ‖(a : ℂ)⁻¹ • (Ad (V i (x - unit _ i))⁻¹ (w (x - unit _ i)) - w x)‖ ≤
          (2 * Real.exp (r * R.L) + 1) * C * Real.exp (-(r * dB S y p)) * M
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
        refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add ((hAd i _ _).trans (mul_le_mul_of_nonneg_left hPrev (by norm_num))) hAt))
          (inv_nonneg.mpr (a0_pos S).le)).trans_eq ?_
        dsimp only [a]
        field_simp [(a0_pos S).ne']
        <;> ring
  · intro b f hfM hf
    let g := AdF1 v f
    have hg₀ i z (hz : z ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : g i z = 0 := by
      change Ad (v z) (f i z) = 0
      rw [hf i z hz]
      simp [Ad]
    have hgM i z : hs (g i z) ≤ M :=
      (hs_le_opNorm hN _).trans ((hPull (f i) z).le.trans (hfM i z))
    have hInv : AdF1 u g = f := AdF1_inv u f
    have hw : 0 ≤ s * Real.exp (-(r * dB S y p)) * M :=
      mul_nonneg (mul_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) (Real.exp_pos _).le) hM
    have hbound : ‖F (physicalScalarDivergence S V b f) x‖ ≤ C * (s * Real.exp (-(r * dB S y p)) * M) := by
      cases b
      · rw [physicalScalarDivergence_backward]
        have h := hSourceB y.2 p.2 hx hM hg₀ hgM
        rw [hInv, hv, hr'] at h
        exact hLift _ _ _ hKv hw (h.trans_eq (by dsimp only [s, a, aB, dB]; ring))
      · have he : physicalScalarDivergence S V true f =
            fun z => ∑ μ, Dfw (a : ℂ) V μ (f μ) z := by
          funext z
          simp only [a, physicalScalarDivergence, Finset.sum_apply, physicalScalarDifference_apply, ite_true]
        rw [he]
        have h := hSourceF y.2 p.2 hx hM hg₀ hgM
        rw [hInv, hv, hr', hSL] at h
        exact hLift _ _ _ hKf hw (h.trans_eq (by dsimp only [nf, s, a, aB, dB]; rw [hSL]; ring))
    exact hbound.trans ((mul_le_mul_of_nonneg_right hB₀ hw).trans_eq (by dsimp only [E]; ring))

end CoreLean.WalkLocal
