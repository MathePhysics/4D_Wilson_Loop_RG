/-
The local block bound of `G'_□𝒟` used in `lem:domain-difference`(iii) of BALABAN_CORE.tex, on the fine model
(`lem:cube-small-field`(iii), the bound `(B_sf, 1, δ)`): for a point `y'` of `𝐁` within `2Ma_j` of the centre of `□`, a
`0`-form `g` supported in `Δ(y')` with `|g| ≤ g_s`, and `𝒟 = D_{𝐔,κ}` or `D^*_{𝐔,κ}`,
`|(G'_□𝒟g)(z')| ≤ √N·8e^{(7/8)δ(L+2)}C_v a^□(z') e^{-(7/8)δd(y^□(z'), y')} g_s` at every site `z'`.

In the frame of the cube, `Ad_{u⁻¹}𝒟_𝐔g = 𝒟_V(Ad_{u⁻¹}g)` at every site (`Dfw_gauge_at`, `Dbw_gauge_at` on the bonds from
the sites near `Ω_D^□`, where `𝐔 = V^u`; both sides vanish elsewhere), and the bound is `FD_fw`, `FD_bw` with `h = 1`.

* `local_value_D`.
-/
module

public import CoreLean.WalkDomDiffInst
public import CoreLean.WalkUnitsL2DD
public import CoreLean.WalkUnitsL2WDD

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
include hq in
/-- **The local block bound of `G'_□𝒟` at every site.** -/
theorem local_value_D [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    (g : Site (SequenceAverages.N0 S) → Mat) {y' : Site (SequenceAverages.N0 S)} (hy'B : y' ∈ detB S.toDomSeq)
    (hy'c : dist (S.ef y') (cubeC hM hR (q := q)) ≤ 2 * sM S q.1) {gs : ℝ} (hgs : 0 ≤ gs)
    (hgsupp : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → g x = 0) (hgb : ∀ x, ‖g x‖ ≤ gs)
    {ε : ℝ} (hε : Real.log S.L / (((cubeT hM hR hq hme heM).R * (cubeT hM hR hq hme heM).L ^
      (cubeT hM hR hq hme heM).mM : ℕ) : ℝ) ≤ ε) (hεδ : ε ≤ 7 / 8 * δ)
    (b : Bool) (κ : Fin 4) (z' : Site (SequenceAverages.N0 S)) :
    ‖Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
        (Dd b U κ g) z'‖ ≤
      Real.sqrt N * (8 * Real.exp (7 / 8 * δ * ((cubeT hM hR hq hme heM).L + 2)) *
          Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
            (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4)) * (S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc y')⁻¹) *
        (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
        Real.exp (-((7 / 8 * δ - ε) * S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y')) * gs := by
  classical
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hδ := H.hδ0
  set D := cubeLoc hM hR hme heM (r := 0) hq
  have hWc := isWalkCube_of_InD hM hR hq
  have hsMpos := sM_pos (S := S) q.1
  set T := cubeT hM hR hq hme heM with hTd
  set V := cfgX (truncD T (cubeD (S := S) hM hR hq hme heM) B) with hVd
  set lam : Site (SequenceAverages.N0 S) → Mat := fun x => Ad (u x)⁻¹ (g x) with hlamd
  have hgD : ∀ x, x ∉ cubeD (S := S) hM hR hq hme heM → g x = 0 := fun x hx =>
    hgsupp x fun hxB => hx (blk_near_cubeD hM hR hq hme heM hy'c hxB)
  have hAd0 : ∀ (W : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W 0 = 0 := fun W => by simp [Ad]
  have hAdinv : ∀ x (X : Mat), Ad (u x) (Ad (u x)⁻¹ X) = X := fun x X => by
    have := Ad_inv_Ad (u x)⁻¹ X; rwa [inv_inv] at this
  have hg' : (fun z => Ad (u z) (lam z)) = g := funext fun z => hAdinv z (g z)
  have hnear : ∀ x x', x' ∈ cubeD (S := S) hM hR hq hme heM → Blocks.dinf x x' ≤ 1 →
      x ∈ nearD T (cubeD (S := S) hM hR hq hme heM) := fun x x' hx' hd => ⟨x', hx', hd⟩
  -- the differences in the frame of the cube
  have hlamDp : ∀ z : Site (SequenceAverages.N0 S), Ad (u z)⁻¹ (Dd b U κ g z) = Dd b V κ lam z := by
    intro z
    cases b
    · change Ad (u z)⁻¹ (Dbw 1 U κ g z) = Dbw 1 V κ lam z
      by_cases hz : z - unit _ κ ∈ nearD T (cubeD (S := S) hM hR hq hme heM)
      · have h := Dbw_gauge_at U V u κ z (hbond κ _ hz) lam
        rw [hg'] at h
        rw [h, Ad_inv_Ad]
        exact rfl
      · have h1 : z ∉ cubeD (S := S) hM hR hq hme heM := fun hzD =>
          hz (hnear _ z hzD (dinf_sub_unit z κ))
        have h2 : z - unit _ κ ∉ cubeD (S := S) hM hR hq hme heM := fun h => hz (mem_nearD_of_mem h)
        have hl1 : lam z = 0 := by simp only [hlamd, hgD z h1, hAd0]
        have hl2 : lam (z - unit (SequenceAverages.N0 S) κ) = 0 := by simp only [hlamd, hgD _ h2, hAd0]
        change Ad (u z)⁻¹ ((1 : ℂ)⁻¹ • (Ad (U.val ⟨z, κ, false⟩) (g (z - unit (SequenceAverages.N0 S) κ)) - g z)) =
          (1 : ℂ)⁻¹ • (Ad (V.val ⟨z, κ, false⟩) (lam (z - unit (SequenceAverages.N0 S) κ)) - lam z)
        rw [hl1, hl2, hgD z h1, hgD _ h2]
        simp [hAd0]
    · change Ad (u z)⁻¹ (Dfw 1 U κ g z) = Dfw 1 V κ lam z
      by_cases hz : z ∈ nearD T (cubeD (S := S) hM hR hq hme heM)
      · have h := Dfw_gauge_at U V u κ z (hbond κ z hz) lam
        rw [hg'] at h
        rw [h, Ad_inv_Ad]
        exact rfl
      · have h1 : z ∉ cubeD (S := S) hM hR hq hme heM := fun hzD => hz (mem_nearD_of_mem hzD)
        have h2 : z + unit _ κ ∉ cubeD (S := S) hM hR hq hme heM := fun h =>
          hz (hnear _ _ h (by rw [Blocks.dinf_comm]; exact dinf_add_unit z κ))
        have hl1 : lam z = 0 := by simp only [hlamd, hgD z h1, hAd0]
        have hl2 : lam (z + unit (SequenceAverages.N0 S) κ) = 0 := by simp only [hlamd, hgD _ h2, hAd0]
        change Ad (u z)⁻¹ ((1 : ℂ)⁻¹ • (Ad (U κ z) (g (z + unit (SequenceAverages.N0 S) κ)) - g z)) =
          (1 : ℂ)⁻¹ • (Ad (V κ z) (lam (z + unit (SequenceAverages.N0 S) κ)) - lam z)
        rw [hl1, hl2, hgD z h1, hgD _ h2]
        simp [hAd0]
  have hlamD : SFCov.AdL0 T (fun x => (u x)⁻¹) (Dd b U κ g) = Dd b V κ lam := funext hlamDp
  -- the value in the frame of the cube
  have hval : Gp' T.toDomSeq U (Wf T U) (cubeD (S := S) hM hR hq hme heM) (Dd b U κ g) z' =
      Ad (u z') (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM) (Dd b V κ lam) z') := by
    have e3 : Gp' T.toDomSeq U (Wf T U) (cubeD (S := S) hM hR hq hme heM) (Dd b U κ g) =
        SFCov.AdL0 T u (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM)
          (SFCov.AdL0 T (fun x => (u x)⁻¹) (Dd b U κ g))) := by
      rw [hGp]; rfl
    rw [hlamD] at e3
    exact congrArg (fun v => v z') e3
  rw [hval, SupportCont.opNorm_Ad_unitary (hu z')]
  -- the point `y'` in the local sequence
  have hnear' : dist (S.ef y') (cubeC hM hR (q := q)) ≤ (3 + (0 : ℕ)) * sM S q.1 := by
    push_cast; linarith
  have hscy : T.toDomSeq.sc y' = S.toDomSeq.sc y' :=
    sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc y' hnear' n
  have hy'T : y' ∈ detB T.toDomSeq := by
    refine (mem_detB_iff_inLat T y').2 ?_
    have h := (mem_detB_iff_inLat S y').1 hy'B
    rw [← hscy] at h
    exact h
  have hsupp : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y' → lam x' = 0 := fun x' hx' => by
    have hg0 : g x' = 0 := hgsupp x' fun h => hx' (by rw [hscy]; exact h)
    simp only [hlamd, hg0, hAd0]
  have hbd : ∀ x', hs (lam x') ≤ gs := fun x' => by
    calc hs (lam x') = hs (g x') := hs_Ad_unitary (SupportCont.unitary_inv (hu x')) (g x')
      _ ≤ ‖g x'‖ := hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _
      _ ≤ gs := hgb x'
  have hm1 : ∀ v : Site (SequenceAverages.N0 T) → Mat, hmul (fun _ => (1 : ℝ)) v = v := fun v =>
    funext fun z => by simp [hmul]
  have hyT := bc_mem_detB T z'
  have hxT := mem_blk_bc T z'
  have hE1 : 1 ≤ Real.exp (7 / 8 * δ * (T.L + 2)) := Real.one_le_exp (by positivity)
  set K := 8 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) with hKd
  -- the frame bound
  have hF : hs (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM) (Dd b V κ lam) z') ≤
      K * Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') y')) *
        ((T.L : ℝ) ^ T.toDomSeq.sc (bc T.toDomSeq z') * gs) := by
    have hC := hcn.1
    have hP : 0 ≤ Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') y')) *
        ((T.L : ℝ) ^ T.toDomSeq.sc (bc T.toDomSeq z') * gs) := by positivity
    cases b
    · change hs (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM) (Dbw 1 V κ lam) z') ≤ _
      have h := FD_bw H (fun _ => (1 : ℝ)) (fun z => by simp) (m1 := 0) hyT hy'T hxT κ (fun z => by simp)
        hgs hsupp hbd
      rw [hm1, hm1] at h
      refine h.trans ?_
      simp only [zero_mul, mul_zero, add_zero]
      calc Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') y')) *
            ((T.L : ℝ) ^ T.toDomSeq.sc (bc T.toDomSeq z') * gs)
          = Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') y')) *
            ((T.L : ℝ) ^ T.toDomSeq.sc (bc T.toDomSeq z') * gs)) := by ring
        _ ≤ K * (Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') y')) *
            ((T.L : ℝ) ^ T.toDomSeq.sc (bc T.toDomSeq z') * gs)) := by
            refine mul_le_mul_of_nonneg_right ?_ hP
            simp only [hKd]; nlinarith
        _ = _ := by ring
    · change hs (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM) (Dfw 1 V κ lam) z') ≤ _
      have h := FD_fw H (fun _ => (1 : ℝ)) (fun z => by simp) (m1 := 0) hyT hy'T hxT κ (fun z => by simp)
        hgs hsupp hbd
      rw [hm1, hm1] at h
      refine h.trans (le_of_eq ?_)
      simp only [hKd, zero_mul, mul_zero, add_zero]
      ring
  -- the side of the local block by `lem:distance`(ii) for the local sequence, then the given distance
  set x' := bc T.toDomSeq z' with hx'd
  have hdd : S.dF x' y' ≤ T.dF x' y' := dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) x' y'
  have hd0 : 0 ≤ S.dF x' y' := ENNReal.toReal_nonneg
  have hpw := (pow_sc_le_dF T y' x').2
  rw [T.dF_comm y' x', hscy] at hpw
  have hsc2 : T.toDomSeq.sc x' = T.toDomSeq.sc z' := sc_bc T.toDomSeq z'
  have hTL : (T.L : ℝ) = S.L := rfl
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hpowx : (S.L : ℝ) ^ T.toDomSeq.sc x' = (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') *
      ((S.L : ℝ) ^ T.toDomSeq.sc x')⁻¹ := by
    rw [hsc2, two_mul, pow_add]; field_simp
  rw [hTL] at hF
  rw [hpowx] at hF
  have hεT : Real.log S.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) * T.dF x' y' ≤ ε * T.dF x' y' :=
    mul_le_mul_of_nonneg_right hε (hd0.trans hdd)
  have hexp : Real.exp (-(7 / 8 * δ * T.dF x' y')) *
      Real.exp (Real.log S.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) * T.dF x' y') ≤
      Real.exp (-((7 / 8 * δ - ε) * S.dF x' y')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left hdd (by linarith : (0 : ℝ) ≤ 7 / 8 * δ - ε)
    nlinarith
  have hK0 : 0 ≤ K := by simp only [hKd]; have := hcn.1; positivity
  have hP2 : (0 : ℝ) ≤ (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') := by positivity
  calc ‖Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM) (Dd b V κ lam) z'‖
      ≤ Real.sqrt N * hs (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM) (Dd b V κ lam) z') :=
        CoreLean.opNorm_le_sqrt_mul_hs _
    _ ≤ Real.sqrt N * (K * Real.exp (-(7 / 8 * δ * T.dF x' y')) *
          ((S.L : ℝ) ^ (2 * T.toDomSeq.sc z') * ((S.L : ℝ) ^ T.toDomSeq.sc x')⁻¹ * gs)) :=
        mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt N * (K * Real.exp (-(7 / 8 * δ * T.dF x' y')) *
          ((S.L : ℝ) ^ (2 * T.toDomSeq.sc z') * (S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc y')⁻¹ *
            Real.exp (Real.log S.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) * T.dF x' y')) * gs)) := by
        gcongr
    _ = Real.sqrt N * K * (S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc y')⁻¹) * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') *
          (Real.exp (-(7 / 8 * δ * T.dF x' y')) *
            Real.exp (Real.log S.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) * T.dF x' y')) * gs := by ring
    _ ≤ Real.sqrt N * K * (S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc y')⁻¹) * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') *
          Real.exp (-((7 / 8 * δ - ε) * S.dF x' y')) * gs := by gcongr
    _ = Real.sqrt N * (8 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) *
          (S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc y')⁻¹) * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') *
          Real.exp (-((7 / 8 * δ - ε) * S.dF x' y')) * gs := by simp only [hKd]
    _ = _ := rfl

end WalkLocal
end CoreLean

end
