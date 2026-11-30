/-
`lem:cube-small-field`(iii) for `G'` of the fine model with the relation of the configuration and the gauge-fixed one on the
bonds near the Dirichlet domain of the local sequence (`cube_fine_ops_U`), and the covariance of the differences under
gauge transformations at a site (BALABAN_CORE.tex, `lem:walk-cube`(ii), (iii)): the bounds of `lem:walk-units`(i) at the
configuration `𝐔` from those in the frame of `ScalarHyp`.

* `cube_fine_ops_U`: `cube_fine_ops` with `𝐔 = (e^{i truncD B})^u` on the bonds from the sites of `nearD`;
* `Dfw_gauge_at`, `Dbw_gauge_at`, `Lap_gauge_at`: `D_{𝐔,ν}(Ad_u w)(x) = Ad_{u(x)}(D_{V,ν}w)(x)` where `𝐔 = V^u` on the bonds
  concerned, and the same for `D^*` and `Δ`.
-/
import CoreLean.WalkUnits

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox WalkBridge PartitionUnity CompressedInverse
  SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

set_option maxHeartbeats 3200000 in
/-- **`cube_fine_ops` with the relation on the bonds**: in addition, `𝐔 = (e^{i truncD B})^u` on the bonds from the sites
within the distance `1` of the Dirichlet domain of the local sequence. -/
theorem cube_fine_ops_U [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a KoW CW' : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' r : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q),
        r ≤ 4 → 2 ≤ e → S.L = L → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) (r + 5)) U α α₁ →
          ∃ (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN),
            (∀ x, u x ∈ G.carrier) ∧ (∀ μ x, B μ x ∈ G.lieC) ∧
            MCond (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N ∧
            IsUnit (ckern (piD (cubeDir (S := S) hM hR hme heM (r := r) hq))
              (DeltaS (cubeDS hM hR hme heM (r := r) hq) U (cubeW hM hR hme heM (r := r) hq U))) ∧
            Gp' (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq U (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom U)
                (cubeDir (S := S) hM hR hme heM (r := r) hq) =
              SFCov.AdL0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom u *
                Gp' (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq
                  (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B))
                  (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
                    (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)))
                  (cubeDir (S := S) hM hR hme heM (r := r) hq) *
                SFCov.AdL0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (fun x => (u x)⁻¹) ∧
            ScalarHyp (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
              (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)
              (18 * (S.L : ℝ) ^ 2 * (α + α₁))
              (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
                (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)))
              (etaW (cubeLoc hM hR hme heM (r := r) hq).toSeqDom N KoW CW' (18 * (S.L : ℝ) ^ 2 * (α + α₁)))
              (cubeDir (S := S) hM hR hme heM (r := r) hq) (dsf0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) ∧
            piD (N := N) (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) (cubeDir (S := S) hM hR hme heM (r := r) hq) * DeltaS (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq U (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom U) =
              piD (N := N) (n := SequenceAverages.N0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom) (cubeDir (S := S) hM hR hme heM (r := r) hq) * DeltaS (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u) (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u)) ∧
            DeltaS (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u) (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom ((cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u)) * SFCov.AdL0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom u =
              SFCov.AdL0 (cubeLoc hM hR hme heM (r := r) hq).toSeqDom u * DeltaS (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)) (Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B))) ∧
            (∀ μ x, x ∈ nearD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) →
              U μ x = (cfgX (truncD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) B)).gauge u μ x) := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hF⟩ := fine_ops_sfG G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, KoW, CW', ha, ?_⟩
  intro S hM hR e m' r hme heM q hq hr he hSL hm hRe U α α₁ hα hα₁ hsum hsa hS
  obtain ⟨B, u, huG, hBc, hUe, hval, hdiff⟩ := small_field_B G hG hα hα₁ hsum hS
  have hW := cubeDir_wide hM hR hme heM (r := r) hq he
  have hreg := regB hM hR hme heM (r := r) hq (by linarith) hval hdiff
  have hU : ∀ μ x, x ∈ nearD (cubeLoc hM hR hme heM (r := r) hq).toSeqDom (cubeDir (S := S) hM hR hme heM (r := r) hq) →
      U μ x = (cfgX B).gauge u μ x := fun μ x hx =>
    hUe μ x (near_mem_tcube hM hR hme heM hq hx
      (le_of_eq_of_le (dinf_self'' S x) (by norm_num)))
      (near_mem_tcube hM hR hme heM hq hx ((dinf_add_unit x μ).trans (by norm_num)))
  obtain ⟨hMC, hK, hGp, H, hDl, hDg⟩ := hF (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hSL hm hRe B
    (18 * (S.L : ℝ) ^ 2 * (α + α₁)) (cubeDir (S := S) hM hR hme heM (r := r) hq) hW hreg (by positivity) hsa hBc u huG
    U hU
  exact ⟨B, u, huG, hBc, hMC, hK, hGp, H, hDl, hDg, fun μ x hx => by
    rw [hU μ x hx]; unfold Config.gauge cfgX truncD; split_ifs with h0
    rfl⟩


section Gauge

variable {n : ℕ} [NeZero n]

/-- `D_{𝐔,ν}(Ad_uw)(x) = Ad_{u(x)}(D_{V,ν}w)(x)` if `𝐔(x, x + e_ν) = u(x)V(x, x + e_ν)u(x + e_ν)⁻¹`. -/
lemma Dfw_gauge_at (U V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (ν : Fin 4) (x : Site n)
    (hb : U ν x = V.gauge u ν x) (w : Site n → Matrix (Fin N) (Fin N) ℂ) :
    Dfw 1 U ν (fun z => Ad (u z) (w z)) x = Ad (u x) (Dfw 1 V ν w x) := by
  simp only [Dfw, inv_one, one_smul, hb, Config.gauge, Ad_mul, Ad_inv_Ad, Ad_sub]

/-- `D^*_{𝐔,ν}(Ad_uw)(x) = Ad_{u(x)}(D^*_{V,ν}w)(x)` if `𝐔(x - e_ν, x) = u(x - e_ν)V(x - e_ν, x)u(x)⁻¹`. -/
lemma Dbw_gauge_at (U V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (ν : Fin 4) (x : Site n)
    (hb : U ν (x - unit n ν) = V.gauge u ν (x - unit n ν)) (w : Site n → Matrix (Fin N) (Fin N) ℂ) :
    Dbw 1 U ν (fun z => Ad (u z) (w z)) x = Ad (u x) (Dbw 1 V ν w x) := by
  have hU : U.val ⟨x, ν, false⟩ = (U ν (x - unit n ν))⁻¹ := rfl
  have hV : V.val ⟨x, ν, false⟩ = (V ν (x - unit n ν))⁻¹ := rfl
  simp only [Dbw, inv_one, one_smul, hU, hV, hb, Config.gauge, sub_add_cancel, mul_inv_rev, inv_inv, Ad_mul,
    Ad_inv_Ad, Ad_sub]

/-- `Δ_𝐔(Ad_uw)(x) = Ad_{u(x)}(Δ_Vw)(x)` if `𝐔 = V^u` on the bonds from `x` and from `x - e_ν`. -/
lemma Lap_gauge_at (U V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (x : Site n)
    (hb : ∀ ν, U ν x = V.gauge u ν x ∧ U ν (x - unit n ν) = V.gauge u ν (x - unit n ν))
    (w : Site n → Matrix (Fin N) (Fin N) ℂ) :
    Lap 1 U (fun z => Ad (u z) (w z)) x = Ad (u x) (Lap 1 V w x) := by
  simp only [Lap]
  rw [Ad_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have e : ∀ z, z = x ∨ z = x - unit n ν →
      Dfw 1 U ν (fun z => Ad (u z) (w z)) z = Ad (u z) (Dfw 1 V ν w z) := by
    rintro z (rfl | rfl)
    · exact Dfw_gauge_at U V u ν z (hb ν).1 w
    · exact Dfw_gauge_at U V u ν _ (hb ν).2 w
  have hU : U.val ⟨x, ν, false⟩ = (U ν (x - unit n ν))⁻¹ := rfl
  have hV : V.val ⟨x, ν, false⟩ = (V ν (x - unit n ν))⁻¹ := rfl
  simp only [Dbw, inv_one, one_smul, hU, hV]
  rw [e x (Or.inl rfl), e (x - unit n ν) (Or.inr rfl), (hb ν).2]
  simp only [Config.gauge, sub_add_cancel, mul_inv_rev, inv_inv, Ad_mul, Ad_inv_Ad, Ad_sub]

end Gauge

section Transfer

variable [NeZero N]

variable {T : SeqDom}

lemma mem_nearD_sub {ΩD : Set (Site (SequenceAverages.N0 T))} {x : Site (SequenceAverages.N0 T)} (hx : x ∈ ΩD)
    (ν : Fin 4) : x - unit _ ν ∈ nearD T ΩD :=
  ⟨x, hx, by have := SFBounds.dinf_add_unit' T (x - unit _ ν) ν; rwa [sub_add_cancel, Blocks.dinf_comm] at this⟩

/-- `F_𝐔 = Ad_uF_VAd_u⁻¹` for `G'_𝐔 = Ad_uG'_VAd_u⁻¹`. -/
lemma FL_gauge (ΩD : Set (Site (SequenceAverages.N0 T))) (U V : Config N (SequenceAverages.N0 T))
    (u : Site (SequenceAverages.N0 T) → GLN)
    (hGp : Gp' T.toDomSeq U (Wf T U) ΩD = SFCov.AdL0 T u * Gp' T.toDomSeq V (Wf T V) ΩD * SFCov.AdL0 T (fun x => (u x)⁻¹))
    (h : Site (SequenceAverages.N0 T) → ℝ) (lam : Site (SequenceAverages.N0 T) → Mat) :
    FL T U (Wf T U) ΩD h lam = SFCov.AdL0 T u (FL T V (Wf T V) ΩD h (SFCov.AdL0 T (fun x => (u x)⁻¹) lam)) := by
  rw [FL_apply, FL_apply, hGp]
  simp only [Module.End.mul_apply]
  rw [← hmul_AdL0 (S := T) (fun x => (u x)⁻¹) h lam, hmul_AdL0]

/-- `Ad_u⁻¹(D_{𝐔,ν}λ)(z) = (D_{V,ν}Ad_u⁻¹λ)(z)` where `𝐔 = V^u` on the bond `(z, z + e_ν)`. -/
lemma AdInv_Dfw (U V : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN) (ν : Fin 4)
    (z : Site (SequenceAverages.N0 T)) (hb : U ν z = V.gauge u ν z) (lam : Site (SequenceAverages.N0 T) → Mat) :
    Ad (u z)⁻¹ (Dfw 1 U ν lam z) = Dfw 1 V ν (SFCov.AdL0 T (fun x => (u x)⁻¹) lam) z := by
  have e := Dfw_gauge_at U V u ν z hb (SFCov.AdL0 T (fun x => (u x)⁻¹) lam)
  have e2 : (fun z => Ad (u z) (SFCov.AdL0 T (fun x => (u x)⁻¹) lam z)) = lam := by
    funext z'; simp only [SFCov.AdL0_apply]; rw [← Ad_mul, mul_inv_cancel, Ad_one]
  rw [e2] at e
  rw [e, Ad_inv_Ad]

/-- `Ad_u⁻¹(D^*_{𝐔,ν}λ)(z) = (D^*_{V,ν}Ad_u⁻¹λ)(z)` where `𝐔 = V^u` on the bond `(z - e_ν, z)`. -/
lemma AdInv_Dbw (U V : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN) (ν : Fin 4)
    (z : Site (SequenceAverages.N0 T)) (hb : U ν (z - unit _ ν) = V.gauge u ν (z - unit _ ν))
    (lam : Site (SequenceAverages.N0 T) → Mat) :
    Ad (u z)⁻¹ (Dbw 1 U ν lam z) = Dbw 1 V ν (SFCov.AdL0 T (fun x => (u x)⁻¹) lam) z := by
  have e := Dbw_gauge_at U V u ν z hb (SFCov.AdL0 T (fun x => (u x)⁻¹) lam)
  have e2 : (fun z => Ad (u z) (SFCov.AdL0 T (fun x => (u x)⁻¹) lam z)) = lam := by
    funext z'; simp only [SFCov.AdL0_apply]; rw [← Ad_mul, mul_inv_cancel, Ad_one]
  rw [e2] at e
  rw [e, Ad_inv_Ad]

set_option maxHeartbeats 3200000 in
/-- **The operators of `lem:walk-units`(i) at `𝐔` are those at `V` conjugated by `u`** at a site `x` of the Dirichlet
domain, for `h` supported in the domain, where `G'_𝐔 = Ad_uG'_VAd_u⁻¹` and `𝐔 = V^u` on the bonds from the sites of
`nearD`; the Hilbert–Schmidt norms agree, with the argument `Ad_u⁻¹λ` at `V`. -/
theorem units_i_gauge (ΩD : Set (Site (SequenceAverages.N0 T))) (U V : Config N (SequenceAverages.N0 T))
    (u : Site (SequenceAverages.N0 T) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hGp : Gp' T.toDomSeq U (Wf T U) ΩD = SFCov.AdL0 T u * Gp' T.toDomSeq V (Wf T V) ΩD * SFCov.AdL0 T (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD T ΩD → U μ z = V.gauge u μ z)
    (h : Site (SequenceAverages.N0 T) → ℝ) (hhD : ∀ z, h z ≠ 0 → z ∈ ΩD) {x : Site (SequenceAverages.N0 T)}
    (hxD : x ∈ ΩD) (lam : Site (SequenceAverages.N0 T) → Mat) (ν : Fin 4) :
    hs (Dfw 1 U ν (FL T U (Wf T U) ΩD h lam) x) =
        hs (Dfw 1 V ν (FL T V (Wf T V) ΩD h (SFCov.AdL0 T (fun x => (u x)⁻¹) lam)) x) ∧
      hs (Dbw 1 U ν (FL T U (Wf T U) ΩD h lam) x) =
        hs (Dbw 1 V ν (FL T V (Wf T V) ΩD h (SFCov.AdL0 T (fun x => (u x)⁻¹) lam)) x) ∧
      hs (FL T U (Wf T U) ΩD h (Dfw 1 U ν lam) x) =
        hs (FL T V (Wf T V) ΩD h (Dfw 1 V ν (SFCov.AdL0 T (fun x => (u x)⁻¹) lam)) x) ∧
      hs (FL T U (Wf T U) ΩD h (Dbw 1 U ν lam) x) =
        hs (FL T V (Wf T V) ΩD h (Dbw 1 V ν (SFCov.AdL0 T (fun x => (u x)⁻¹) lam)) x) ∧
      hs (Lap 1 U (FL T U (Wf T U) ΩD h lam) x) =
        hs (Lap 1 V (FL T V (Wf T V) ΩD h (SFCov.AdL0 T (fun x => (u x)⁻¹) lam)) x) := by
  have hxN : x ∈ nearD T ΩD := mem_nearD_of_mem hxD
  have hF := FL_gauge ΩD U V u hGp h
  -- the argument enters through `h` only
  have hh : ∀ f g : Site (SequenceAverages.N0 T) → Mat, (∀ z, h z ≠ 0 → f z = g z) →
      FL T V (Wf T V) ΩD h f = FL T V (Wf T V) ΩD h g := fun f g hfg => by
    rw [FL_apply, FL_apply]
    congr 2
    funext z
    by_cases hz : h z = 0
    · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
    · simp only [hmul, hfg z hz]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hF, SFCov.AdL0_apply, Dfw_gauge_at U V u ν x (hbond ν x hxN), hs_Ad_unitary (hu x)]
  · rw [hF, SFCov.AdL0_apply, Dbw_gauge_at U V u ν x (hbond ν _ (mem_nearD_sub hxD ν)), hs_Ad_unitary (hu x)]
  · rw [hF, SFCov.AdL0_apply, hs_Ad_unitary (hu x)]
    congr 1
    refine congrFun (hh _ _ fun z hz => ?_) x
    simp only [SFCov.AdL0_apply]
    exact AdInv_Dfw U V u ν z (hbond ν z (mem_nearD_of_mem (hhD z hz))) lam
  · rw [hF, SFCov.AdL0_apply, hs_Ad_unitary (hu x)]
    congr 1
    refine congrFun (hh _ _ fun z hz => ?_) x
    simp only [SFCov.AdL0_apply]
    exact AdInv_Dbw U V u ν z (hbond ν _ (mem_nearD_sub (hhD z hz) ν)) lam
  · rw [hF, SFCov.AdL0_apply, Lap_gauge_at U V u x (fun μ => ⟨hbond μ x hxN, hbond μ _ (mem_nearD_sub hxD μ)⟩),
      hs_Ad_unitary (hu x)]

end Transfer

end WalkLocal
end CoreLean

end
