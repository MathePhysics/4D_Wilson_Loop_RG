/-
`lem:walk-units`(ii) for `ζE'u` on the given sequence (BALABAN_CORE.tex), `E'u = h_□G'_□K'(h_□)u` with the operator
`K'(h_□)` of the given sequence.

* `commE_T_zero_off`: `K'(h)` of the local sequence vanishes on the forms which vanish at the sites of the blocks of
  `ptsQ` (its terms read the form at the neighbours of the support of `h` and on the blocks of the sites of the
  support, which are blocks of the given sequence there);
* `units_ii_assembleP`: `units_ii_assemble` with the locality on a set `P` of sites of the blocks of `ptsQ`;
* `conv_Ep`: the uniform constant of the frame bounds of `E'` for the sources in the blocks of `ptsQ`;
* `units_ii_Ep_S`: `‖ζE'u‖^{(j(y))}_β` with the transports of `𝐔`, from `holder_Ep`, `sup_Ep`, `commE_transfer`.
-/
import CoreLean.WalkUnitsHS5
import CoreLean.WalkUnitsHE2

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

set_option maxHeartbeats 12800000 in
include hq in
/-- **`K'(h)` of the local sequence vanishes on the forms which vanish on the blocks of `ptsQ`.** -/
lemma commE_T_zero_off [NeZero N] (hM3 : 3 ≤ S.mM) (V' : Config N (SequenceAverages.N0 S))
    (W' : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → GLN) (d : Site (SequenceAverages.N0 S) → Mat)
    (hd : ∀ w, bc S.toDomSeq w ∈ ptsQ hM hR (q := q) → d w = 0) (z : Site (SequenceAverages.N0 S)) :
    commE (cubeT hM hR hq hme heM).toDomSeq V' W' (hW S hM hR q) z d = 0 := by
  set T := cubeT hM hR hq hme heM
  set D := cubeLoc hM hR hme heM (r := 0) hq
  set h := hW S hM hR q
  have hself : ∀ w : Site (SequenceAverages.N0 S), Blocks.dinf w w ≤ 1 := fun w => by
    rw [dinf_self'' S w]; omega
  have hnear : ∀ w w0 : Site (SequenceAverages.N0 S), Blocks.dinf w0 w ≤ 1 → h w0 ≠ 0 → d w = 0 :=
    fun w w0 h1 h2 => hd w (ptsQ_of_near_h hM hR (z := w) (z'' := w) rfl h1 h2)
  have hA0 : ∀ W : GLN, Ad W (0 : Mat) = 0 := fun W => by simp [Ad]
  have e1 : commE T.toDomSeq V' W' h z d =
      (((h z : ℝ) : ℂ) • Lap 1 V' d z - Lap 1 V' (hmul h d) z) +
        (((h z : ℝ) : ℂ) • Ncon T.toDomSeq W' d z - Ncon T.toDomSeq W' (hmul h d) z) :=
    DeltaS_comm T.toDomSeq V' W' h d z
  have e2 : ((h z : ℝ) : ℂ) • Lap 1 V' d z - Lap 1 V' (hmul h d) z =
      ∑ μ, ((((h (z + unit _ μ) - h z : ℝ)) : ℂ) • Dfw 1 V' μ d z +
        (((h (z - unit _ μ) - h z : ℝ)) : ℂ) • Dbw 1 V' μ d z +
        (((h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z : ℝ)) : ℂ) • d z) := Lap_comm V' h d z
  have e3 : ((h z : ℝ) : ℂ) • Ncon T.toDomSeq W' d z - Ncon T.toDomSeq W' (hmul h d) z =
      Ncon T.toDomSeq W' (fun x' => (((h z - h x' : ℝ)) : ℂ) • d x') z := Ncon_comm_eq T.toDomSeq W' h d z
  rw [e1, e2, e3]
  -- the terms of the Laplacian
  have hlap : ∀ μ : Fin 4, (((h (z + unit _ μ) - h z : ℝ)) : ℂ) • Dfw 1 V' μ d z +
      (((h (z - unit _ μ) - h z : ℝ)) : ℂ) • Dbw 1 V' μ d z +
      (((h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z : ℝ)) : ℂ) • d z = 0 := by
    intro μ
    have hp1 : Blocks.dinf (z + unit _ μ) z ≤ 1 := dinf_add_unit z μ
    have hp2 : Blocks.dinf z (z + unit _ μ) ≤ 1 := by rw [Blocks.dinf_comm]; exact hp1
    have hm1 : Blocks.dinf (z - unit _ μ) z ≤ 1 := by
      have := dinf_add_unit (z - unit _ μ) μ; rwa [sub_add_cancel, Blocks.dinf_comm] at this
    have hm2 : Blocks.dinf z (z - unit _ μ) ≤ 1 := by rw [Blocks.dinf_comm]; exact hm1
    have t1 : (((h (z + unit _ μ) - h z : ℝ)) : ℂ) • Dfw 1 V' μ d z = 0 := by
      by_cases hc : h (z + unit _ μ) - h z = 0
      · rw [hc]; simp
      · have h0 : d z = 0 ∧ d (z + unit _ μ) = 0 := by
          by_cases h1 : h (z + unit _ μ) ≠ 0
          · exact ⟨hnear z _ hp1 h1, hnear _ _ (hself _) h1⟩
          · push_neg at h1
            have h2 : h z ≠ 0 := fun h0 => hc (by rw [h1, h0]; ring)
            exact ⟨hnear z z (hself z) h2, hnear _ z hp2 h2⟩
        simp only [Dfw, inv_one, one_smul, h0.1, h0.2, hA0, sub_zero, smul_zero]
    have t2 : (((h (z - unit _ μ) - h z : ℝ)) : ℂ) • Dbw 1 V' μ d z = 0 := by
      by_cases hc : h (z - unit _ μ) - h z = 0
      · rw [hc]; simp
      · have h0 : d z = 0 ∧ d (z - unit _ μ) = 0 := by
          by_cases h1 : h (z - unit _ μ) ≠ 0
          · exact ⟨hnear z _ hm1 h1, hnear _ _ (hself _) h1⟩
          · push_neg at h1
            have h2 : h z ≠ 0 := fun h0 => hc (by rw [h1, h0]; ring)
            exact ⟨hnear z z (hself z) h2, hnear _ z hm2 h2⟩
        have hv : V'.val ⟨z, μ, false⟩ = (V' μ (z - unit _ μ))⁻¹ := rfl
        simp only [Dbw, inv_one, one_smul, hv, h0.1, h0.2, hA0, sub_zero, smul_zero]
    have t3 : (((h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z : ℝ)) : ℂ) • d z = 0 := by
      by_cases hc : h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z = 0
      · rw [hc]; simp
      · have h0 : d z = 0 := by
          by_cases h1 : h (z + unit _ μ) ≠ 0
          · exact hnear z _ hp1 h1
          · by_cases h2 : h (z - unit _ μ) ≠ 0
            · exact hnear z _ hm1 h2
            · push_neg at h1 h2
              have h3 : h z ≠ 0 := fun h0 => hc (by rw [h1, h2, h0]; ring)
              exact hnear z z (hself z) h3
        rw [h0, smul_zero]
    rw [t1, t2, t3]; simp
  rw [Finset.sum_eq_zero fun μ _ => hlap μ, zero_add]
  -- the commutator with `𝒩`
  simp only [Ncon]
  rw [avgW_blk T.toDomSeq W' (bc_mem_detB T z)]
  have hzero : ∀ x'' ∈ Blk T.toDomSeq (T.toDomSeq.sc (bc T.toDomSeq z)) (bc T.toDomSeq z),
      Ad (W' (bc T.toDomSeq z) x'') ((((h z - h x'' : ℝ)) : ℂ) • d x'') = 0 := by
    intro x'' hx''
    by_cases hc : h z - h x'' = 0
    · rw [hc]; simp [Ad]
    · have hdx : d x'' = 0 := by
        by_cases hx0 : h x'' ≠ 0
        · exact hnear x'' x'' (hself _) hx0
        · push_neg at hx0
          have hz0 : h z ≠ 0 := fun h0 => hc (by rw [h0, hx0]; ring)
          have h1 := dist_lt_of_hW_ne hM hR (q := q) hz0
          have hWc := isWalkCube_of_InD hM hR hq
          have hsMpos := sM_pos (S := S) q.1
          have hsc : T.toDomSeq.sc z = S.toDomSeq.sc z :=
            sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc z
              (h1.le.trans (by push_cast; linarith)) n
          have hbz : bc T.toDomSeq z = bc S.toDomSeq z := by unfold bc; rw [hsc]; rfl
          have hscb : T.toDomSeq.sc (bc T.toDomSeq z) = S.toDomSeq.sc (bc S.toDomSeq z) :=
            (sc_bc T.toDomSeq z).trans (hsc.trans (sc_bc S.toDomSeq z).symm)
          have hx''S : x'' ∈ Blk S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq z)) (bc S.toDomSeq z) := by
            rw [hscb, hbz] at hx''; exact hx''
          have hb'' : bc S.toDomSeq x'' = bc S.toDomSeq z := bc_of_mem_blk S.toDomSeq (bc_mem_detB S z) hx''S
          exact hd x'' (hb'' ▸ ptsQ_of_near_h hM hR (z := z) (z'' := z) rfl (hself z) hz0)
      rw [hdx, smul_zero, hA0]
  have hS := Finset.sum_eq_zero hzero
  convert (show ((aseq 1 T.toDomSeq.L (T.toDomSeq.sc z) * ((T.toDomSeq.L : ℝ) ^ (2 * T.toDomSeq.sc z))⁻¹ : ℝ) : ℂ) •
      Ad (W' (bc T.toDomSeq z) z)⁻¹ (((((T.toDomSeq.L : ℝ) ^ (4 * T.toDomSeq.sc (bc T.toDomSeq z)) : ℝ) : ℂ))⁻¹ •
        (0 : Mat)) = 0 by rw [smul_zero, hA0, smul_zero]) using 4
  all_goals first | rfl | exact hS


set_option maxHeartbeats 25600000 in
/-- **`units_ii_assemble` with the locality on a set `P` of sites of the blocks of `ptsQ`.** -/
theorem units_ii_assembleP [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (ζ : Site (SequenceAverages.N0 S) → ℝ) (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0)
    (AU AV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) {K : ℝ} (hK : 0 ≤ K)
    (P : Site (SequenceAverages.N0 S) → Prop) (hP : ∀ z, P z → bc S.toDomSeq z ∈ ptsQ hM hR (q := q))
    (hAU : ∀ μ x, ζ x ≠ 0 →
      AU μ x = Ad (u x) (AV (SFCov.AdL0 (cubeT hM hR hq hme heM) (fun z => (u z)⁻¹) μ) x))
    (hloc : ∀ x, ∀ l l' : Site (SequenceAverages.N0 S) → Mat, (∀ z, P z → l z = l' z) → AV l x = AV l' x)
    (hframe : ∀ z ∈ ptsQ hM hR (q := q), ∀ (l : Site (SequenceAverages.N0 S) → Mat),
        (∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc z) z → l x' = 0) → ∀ Λ : ℝ, 0 ≤ Λ → (∀ x', hs (l x') ≤ Λ) →
        Transports.holderNorm S.L ((S.toDomSeq).sc y) (SmallPlaquettes.triv : Config N (SequenceAverages.N0 S)) β
          (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AV l x) ≤
          K * (Real.exp (-(δ * (cubeT hM hR hq hme heM).dF y z)) * Λ))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (μ x') ≤ ν z)
    {F : ℝ} (hF : ∀ x, ‖((ζ x : ℝ) : ℂ) • AU μ x‖ ≤ F) :
    Transports.holderNorm S.L ((S.toDomSeq).sc y) U β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AU μ x) ≤
      ∑ z ∈ ptsQ hM hR (q := q), K * (Real.exp (-(δ * S.dF y z)) * ν z) + 12 * S.L * α₁ * F := by
  classical
  set T := cubeT hM hR hq hme heM
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set X := truncD T ΩD B
  set V := cfgX X
  have hα0 := H.hα0
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  have hsupp : ∀ x, ζ x ≠ 0 → (dinf x y : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y := fun x hx => by
    by_contra hc; push_neg at hc; exact hx (hζs x hc)
  have hnear : ∀ x, (dinf x y : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y → x ∈ nearD T ΩD := fun x hx =>
    mem_nearD_of_mem (tilde_mem_cubeD hM hR hq hme heM hM3 hy hx)
  have hα32 : 32 * T.L * α₁ ≤ 1 := by
    have h64 := H.hα
    have : 32 * (T.L : ℝ) * α₁ ≤ 64 * (T.L : ℝ) ^ 2 * α₁ := by
      have hL1' : (1 : ℝ) ≤ T.L := hL1
      nlinarith [mul_nonneg hα0 (by linarith : (0 : ℝ) ≤ T.L)]
    linarith
  have hRM3 : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h8 := H.hRM8
    have hL1' : (1 : ℝ) ≤ T.L := hL1
    nlinarith
  have hi : (S.toDomSeq).sc y ≤ T.k := hscy ▸ (T.toDomSeq).sc_le y
  have hpairs : ∀ x x' (γ : List (Bond (SequenceAverages.N0 T))), x ≠ x' → Blocks.d1 x x' ≤ T.L ^ (S.toDomSeq).sc y →
      Transports.IsShortest x x' γ → ((ζ x' : ℝ) : ℂ) • AU μ x' ≠ 0 →
        (∀ bd ∈ γ, U.val bd = ((cfgX X).gauge u).val bd) ∧
          ∃ z, T.ef z ∈ T.Ω ((S.toDomSeq).sc y) ∧ Blocks.dinf x' z ≤ T.L ^ (S.toDomSeq).sc y := by
    intro x x' γ hne hd hγ hfx
    have hζx : ζ x' ≠ 0 := fun h0 => hfx (by rw [h0]; simp)
    have hx'y := hsupp x' hζx
    have hdR : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := by exact_mod_cast hd
    have hbtw := Transports.between_of_shortest hγ
    have hp : ∀ p, Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x' → p ∈ nearD T ΩD := fun p hp => by
      have h1 : (@Blocks.d1 (SequenceAverages.N0 S) p x' : ℝ) ≤ @Blocks.d1 (SequenceAverages.N0 S) x x' := by
        exact_mod_cast (show Blocks.d1 p x' ≤ Blocks.d1 x x' by omega)
      have t1 : (@Blocks.dinf (SequenceAverages.N0 S) p y : ℝ) ≤
          @Blocks.dinf (SequenceAverages.N0 S) p x' + @Blocks.dinf (SequenceAverages.N0 S) x' y := by
        exact_mod_cast Blocks.dinf_triangle p x' y
      have t2 : (@Blocks.dinf (SequenceAverages.N0 S) p x' : ℝ) ≤ @Blocks.d1 (SequenceAverages.N0 S) p x' := by
        exact_mod_cast Blocks.dinf_le_d1 p x'
      have hdR' : (@Blocks.d1 (SequenceAverages.N0 S) x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := hdR
      exact hnear p (by linarith)
    refine ⟨fun bd hbd => val_gauge_of_near U V u (nearD T ΩD) hbond bd (hp _ (hbtw bd hbd).1)
      (hp _ (hbtw bd hbd).2), y, hscy ▸ T.ef_mem_sc y, ?_⟩
    have : (Blocks.dinf x' y : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := hx'y.le
    exact_mod_cast this
  have hcmp := Transports.holderNorm_cmp_end T H.hX hα0 hα32 hRM3 hi U u hu hβ0 hβ1
    (fun x => ((ζ x : ℝ) : ℂ) • AU μ x) hF hpairs
  refine hcmp.trans (add_le_add ?_ le_rfl)
  exact S_level_HP hM hR hq hme heM u hu AU AV ζ hK H.hδ0.le P hP hAU hloc hframe μ ν hν0 hν

/-- **The uniform constant of the frame bounds of `E'`** for the sources in the blocks of `ptsQ`. -/
lemma conv_Ep (T : SeqDom) (N : ℕ) {Q δ m1 m2 Λ e : ℝ} (hQ : 0 ≤ Q) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hΛ : 0 ≤ Λ)
    (he : 0 ≤ e) {jy jz : ℕ} (hjz : jz ≤ jy + 2) :
    Q * (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (e * (16 * T.L * Csc T N *
        ((T.L : ℝ) ^ (3 * jz) * (4 * N * ((T.L : ℝ) ^ (2 * jz))⁻¹ * ((m1 * (T.L : ℝ) ^ jz) * Λ)) +
          (T.L : ℝ) ^ (2 * jz) * (m1 * Λ))))) +
      ((∑ _μ : Fin 4, Q * (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (e * (16 * T.L * Csc T N *
        ((T.L : ℝ) ^ (3 * jz) * 0 + (T.L : ℝ) ^ (2 * jz) * (2 * (m1 * Λ))))))) +
      (∑ _μ : Fin 4, Q * (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (e * (16 * T.L * Csc T N *
        ((T.L : ℝ) ^ (3 * jz) * (m2 * (2 * Λ)) + (T.L : ℝ) ^ (2 * jz) * 0)))))) ≤
    (Q * (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3) * (16 * T.L * Csc T N *
      ((4 * N + 9) * m1 * (T.L : ℝ) ^ 4 * (T.L : ℝ) ^ (2 * jy) + 8 * m2 * (T.L : ℝ) ^ 6 * (T.L : ℝ) ^ (3 * jy)))) *
      (e * Λ) := by
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hL0 : (0 : ℝ) < T.L := by linarith
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hp3 : (T.L : ℝ) ^ (3 * jz) * (4 * N * ((T.L : ℝ) ^ (2 * jz))⁻¹ * ((m1 * (T.L : ℝ) ^ jz) * Λ)) =
      4 * N * m1 * (T.L : ℝ) ^ (2 * jz) * Λ := by
    rw [show 3 * jz = 2 * jz + jz by ring, pow_add]
    field_simp
    ring
  have h2 : (T.L : ℝ) ^ (2 * jz) ≤ (T.L : ℝ) ^ 4 * (T.L : ℝ) ^ (2 * jy) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  have h3 : (T.L : ℝ) ^ (3 * jz) ≤ (T.L : ℝ) ^ 6 * (T.L : ℝ) ^ (3 * jy) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hp3]
  have hE : 0 ≤ Q * (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3) * (16 * T.L * Csc T N) * e := by positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc _ = Q * (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3) * (16 * T.L * Csc T N) * e *
        ((4 * N + 9) * m1 * (T.L : ℝ) ^ (2 * jz) * Λ + 8 * m2 * (T.L : ℝ) ^ (3 * jz) * Λ) := by ring
    _ ≤ Q * (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3) * (16 * T.L * Csc T N) * e *
        ((4 * N + 9) * m1 * ((T.L : ℝ) ^ 4 * (T.L : ℝ) ^ (2 * jy)) * Λ +
          8 * m2 * ((T.L : ℝ) ^ 6 * (T.L : ℝ) ^ (3 * jy)) * Λ) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hE
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hΛ
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hΛ
    _ = _ := by ring

end WalkLocal
end CoreLean

end
