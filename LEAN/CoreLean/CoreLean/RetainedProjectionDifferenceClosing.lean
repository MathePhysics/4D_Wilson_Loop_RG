module

public import CoreLean.RetainedProjectionDifferenceCentral
public import CoreLean.RetainedProjectionDifferenceExteriorCube
public import CoreLean.RetainedProjectionDifferenceInterior
public import CoreLean.RetainedProjectionDifferenceInverse
public import CoreLean.RetainedProjectionDifferenceLocalData
public import CoreLean.WalkDirichletProjectionMiddle

@[expose] public section

/-! Assemble the five products and the three clauses at a retained cube. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds BlockCalc SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "a" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a * aB S y)
local notation "gap" => ((S.L : ℝ)^S.mM / (S.L : ℝ)^3)
set_option quotPrecheck false in
local notation "blk[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

private theorem retained_projection_five_norm {E : Type*} [SeminormedAddCommGroup E]
    (u v w s t : E) {b₁ b₂ b₃ b₄ b₅ : ℝ}
    (hu : ‖u‖ ≤ b₁) (hv : ‖v‖ ≤ b₂) (hw : ‖w‖ ≤ b₃) (hs : ‖s‖ ≤ b₄) (ht : ‖t‖ ≤ b₅) :
    ‖u + v + w + s - t‖ ≤ b₁ + b₂ + b₃ + b₄ + b₅ :=
  (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hu hv)) hw)) hs)) ht)

private theorem retained_projection_five_coefficient {L δ cSum Bsf Cn : ℝ}
    (hL : 1 ≤ L) (hc : 1 ≤ cSum) (hB : 0 ≤ Bsf) (hCn : 0 ≤ Cn) :
    let Bg := 2304 * Cn * Bsf
    let Bc := 96 * Bsf
    let Kd := retainedDomainDifferenceCoefficient L δ cSum Bsf Cn
    let Kc := retainedBlockInverseDifferenceCoefficient L δ cSum Bsf Cn
    let A := 8 * cSum^2 * L^6
    A * (Kd * Bc * Bg) + A * (Bsf * Kc * Bg) + A * (Bsf * Bsf * Kd) +
      A * (Bg^2 * Bc) + A * Bsf^3 ≤ retainedProjectionDifferenceCoefficient L δ cSum Bsf Cn := by
  intro Bg Bc Kd Kc A
  have hL0 := zero_le_one.trans hL
  have hc0 := zero_le_one.trans hc
  have hg : 0 ≤ Bg := by dsimp only [Bg]; positivity
  have hb : 0 ≤ Bc := by dsimp only [Bc]; positivity
  have hd : 0 ≤ Kd := by dsimp only [Kd, retainedDomainDifferenceCoefficient]; positivity
  have hk : 0 ≤ Kc := by dsimp only [Kc, retainedBlockInverseDifferenceCoefficient]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have ha : 1 ≤ 2^8 * cSum^2 * L^6 := by
    calc
      1 ≤ (2 : ℝ)^8 * cSum^2 * L^6 := by
        have h1 := one_le_pow₀ hc (n := 2)
        have h2 := one_le_pow₀ hL (n := 6)
        nlinarith only [h1, h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
      _ = _ := rfl
  have hBp : Bg^2 * Bc ≤ retainedProjectionCoefficient L cSum Bsf Cn := by
    unfold retainedProjectionCoefficient
    change Bg^2 * Bc ≤ (2^8 * cSum^2 * L^6) * Bg^2 * Bc
    calc
      _ = (1 * Bg^2) * Bc := by rw [one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg Bg)) hb
  have hScale : A ≤ 2^10 * cSum^3 * L^9 := by
    unfold A
    have hc' := pow_le_pow_right₀ hc (show 2 ≤ 3 by decide)
    have hL' := pow_le_pow_right₀ hL (show 6 ≤ 9 by decide)
    gcongr
    norm_num
  calc
    _ = A * (Bg^2 * Bc + Bsf^3 + Kd * Bg * Bc + Kc * Bg * Bsf + Kd * Bsf^2) := by ring
    _ ≤ (2^10 * cSum^3 * L^9) * (retainedProjectionCoefficient L cSum Bsf Cn + Bsf^3 +
          Kd * Bg * Bc + Kc * Bg * Bsf + Kd * Bsf^2) := by gcongr
    _ = _ := rfl

/-- The separation for the block summation also bounds the
spacing exponent needed in the products. -/
theorem retained_projection_spacing_exponent {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (hSep : S.toContSeq.r1 β ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ β * ρ / 16 := by
  change max 1 ((16 * Real.log S.L + 4) / (β * ρ)) ≤ _ at hSep
  have h := (div_le_iff₀ (mul_pos hβ hρ)).mp ((le_max_right _ _).trans hSep)
  apply (div_le_iff₀ S.RMS_pos).mpr
  linarith only [h]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
/-- The three clauses of the projection difference lemma, with the
physical block inverse and the retained scalar comparison. -/
theorem retained_projection_difference
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    {δ Bsf Cn Cw : ℝ} (hδ : 0 < δ) (hB : 0 ≤ Bsf) (hCn : 1 ≤ Cn)
    (hSep : S.toContSeq.r1 (1 / 4) (δ / 2 ^ (14 : ℕ)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSepLocal : S.toContSeq.r1 (1 / 4) (δ / 4) ≤ ((S.L ^ e : ℕ) : ℝ))
    (hW : ∀ u ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc u) u,
      Wf S U u x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf S U u x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U u x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hSeries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD U δ Bsf Cw)
    (hDomain : RetainedDomainDifferenceClaims hG hM hR hme heM hD U δ Bsf Cn)
    (hLocal : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
      let Fl := Gp T hG (fun _ => True) logM U 1 Dl
      let Cl := blockSiteInverse hG T Dl U
      IsUnit (ckern (piB T hG Dl) (Mop Fl (Qpseq T (fun _ => True) logM U)
        (QpseqStar T (fun _ => True) logM U))) ∧
      RetainedProjectionScalarFactors (S := T) G U Fl Bsf δ ∧
      BB (fun u => SequenceAverages.a0 T * aB T u) (dB T) Cl
        (nrmD T) (nrmD T) Finset.univ Finset.univ Bsf (-4) δ ∧
      ∀ u ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc u) u,
        Wf T U u x ∈ G.complexified ∧
        ∀ Z : Mat, ‖Ad (Wf T U u x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U u x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    RetainedProjectionDifferenceClaims hG hM hR hme heM hD U δ Bsf Cn := by
  classical
  let D := S.ef ⁻¹' ΩD
  let F : Op := Gp S hG (fun _ => True) logM U 1 D
  let C : Op := blockSiteInverse hG S D U
  let P : Op := PsD S hG (fun _ => True) logM U 1 D
  let cSum := projectionSummationConstant S δ
  let Bg := 2304 * Cn * Bsf
  let Bc := 96 * Bsf
  let Kd := retainedDomainDifferenceCoefficient S.L δ cSum Bsf Cn
  let Kc := retainedBlockInverseDifferenceCoefficient S.L δ cSum Bsf Cn
  let Kp := retainedProjectionDifferenceCoefficient S.L δ cSum Bsf Cn
  have hCn0 := zero_le_one.trans hCn
  have hL0 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hBg : 0 ≤ Bg := by dsimp only [Bg]; positivity
  have hBc : 0 ≤ Bc := by dsimp only [Bc]; positivity
  have hC : BB (fun u => spacing[u]) (dB S) C (nrmD S) (nrmD S) Finset.univ Finset.univ Bc (-4) (δ / 32) :=
    hSeries.2.2.2.1
  have hF := retained_projection_scalar_factors_of_walk U F hB hCn hDomain.1
  have hP := retained_projection_global_blocks hG U D hB hCn hδ hSep hW hDomain.1 hC
  refine ⟨hP, ?_⟩
  intro q hq
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let Fl : Op := Gp T hG (fun _ => True) logM U 1 Dl
  let Cl : Op := blockSiteInverse hG T Dl U
  let Pl : Op := PsD T hG (fun _ => True) logM U 1 Dl
  let J : Op := hmulL (inC hM hR (q := q))
  let I := inF hM hR (q := q)
  let cen := cubeC hM hR (q := q)
  have hq' := inD_of_inDdir S hM hR hD hq
  obtain ⟨hUl, hFl, hCl, hWT⟩ := hLocal q hq
  have hDef := (hDomain.2 q hq).2
  have hSepT : T.toContSeq.r1 (1 / 4) (δ / 4) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    change S.toContSeq.r1 (1 / 4) (δ / 4) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
    rwa [← pow_add, Nat.sub_add_cancel (by omega : m' ≤ e)]
  have hPl := retained_projection_local_blocks (S := T) hG U Dl hB hδ hSepT hWT hFl hCl
  let ε (Z : SeqDom) := Real.log Z.L / ((Z.R * Z.L ^ Z.mM : ℕ) : ℝ)
  have hε : ε S ≤ (1 / 4 : ℝ) * (δ / 2 ^ (14 : ℕ)) / 16 :=
    retained_projection_spacing_exponent (by norm_num) (by positivity) hSep
  have hεT : ε T ≤ (1 / 4 : ℝ) * (δ / 4) / 16 :=
    retained_projection_spacing_exponent (by norm_num) (by positivity) hSepT
  have hSum (ρ : ℝ) (hρ : δ / 2 ^ (16 : ℕ) ≤ ρ) (u : Bp S) :
      ∑ v : Bp S, Real.exp (-(ρ * dB S u v)) ≤ cSum :=
    retained_projection_summation hδ (by norm_num : (0 : ℝ) < 1 / 4) (by positivity) hSep
      (by ring_nf; exact le_rfl) (by norm_num; linarith only [hδ])
      (by rw [show (1 / 4 : ℝ) * (δ / 2 ^ (14 : ℕ)) = δ / 2 ^ (16 : ℕ) by ring]; exact hρ) u
  have hSumT (ρ : ℝ) (hρ : δ / 16 ≤ ρ) (u : Bp T) :
      ∑ v : Bp T, Real.exp (-(ρ * dB T u v)) ≤ cSum :=
    retained_projection_summation hδ (by norm_num : (0 : ℝ) < 1 / 4) (by positivity) hSepT
      (by norm_num; linarith only [hδ]) (by linarith only [hδ])
      (by rw [show (1 / 4 : ℝ) * (δ / 4) = δ / 16 by ring]; exact hρ) u
  have hc : 1 ≤ cSum := by
    let u : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
    have hb := Finset.single_le_sum (f := fun v : Bp S => Real.exp (-(δ * dB S u v)))
      (fun v _ => (Real.exp_pos _).le) (Finset.mem_univ u)
    simpa only [dB, S.dF_self, mul_zero, neg_zero, Real.exp_zero] using
      hb.trans (hSum δ (by norm_num; linarith only [hδ]) u)
  have hc0 := zero_le_one.trans hc
  have hKd : 0 ≤ Kd := by dsimp only [Kd, retainedDomainDifferenceCoefficient]; positivity
  have hKc : 0 ≤ Kc := by dsimp only [Kc, retainedBlockInverseDifferenceCoefficient]; positivity
  have hU := hSeries.units.2.1
  have hInv := retained_projection_block_inverse hG hM hR hme heM hD U q hq hB hCn0 hδ.le
    hU hUl hW hWT hDomain.1 (by simpa only [projectionDifference, projectionSpacingPower, one_mul, Nat.cast_ofNat]
      using (hFl none).1) hDef hC hCl
    (by change 4 * ε S ≤ _; norm_num at hε; linarith only [hε, hδ])
    (by change 4 * ε T ≤ _; linarith only [hεT, hδ])
    (hSum _ (by norm_num; linarith only [hδ])) (hSumT _ (by linarith only [hδ]))
  refine ⟨hPl, ?_, ?_⟩
  · intro f _ hf y hy
    rw [show (2 : ℝ)^7 = 128 by norm_num]
    exact hInv.2 f hf y hy
  · intro l r y p x hx g hg hs hNear
    dsimp only
    have hRate : (2 : ℝ)^9 = 512 := by norm_num
    rw [hRate]
    by_cases hin : y.1 ∈ tcube S q.1 cen 0 ∧ p.1 ∈ tcube S q.1 cen 0
    · rw [ite_eq_left hin]
      by_cases hg0 : g = 0
      · subst g
        simp only [map_zero, Pi.zero_apply, sub_zero, norm_zero, mul_zero, le_refl]
      have hInner (v : Bp S) (hv : v.1 ∈ tcube S q.1 cen 0) : v ∈ I := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h : dist (S.ef v.1) (cubeC hM hR (q := q)) ≤ sM S q.1 := by
          simpa only [tcube, Set.mem_ofPred_eq, Nat.cast_zero, zero_add, one_mul] using hv
        rw [inC, ite_eq_left h]
        exact one_ne_zero
      have hy := hInner y hin.1
      have hp := hInner p hin.2
      have hClose (v : Bp S) (z : Fine) (hz : z ∈ blk[v]) (hz' : z ∈ retainedProjectionInnerCube q.1 cen) :
          v ∈ projectionNearF hM hR q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz, hz'⟩⟩
      have hSide : y ∈ projectionNearF hM hR q ∨ p ∈ projectionNearF hM hR q := by
        rcases hNear with hS | hT
        · have hex : ∃ z, g z ≠ 0 := by
            by_contra hn
            push Not at hn
            exact hg0 (funext hn)
          obtain ⟨z, hz⟩ := hex
          exact Or.inr (hClose p z (Classical.byContradiction fun h => hz (hs z h))
            (Classical.byContradiction fun h => hz (hS z h)))
        · exact Or.inl (hClose y x hx hT)
      have hMid1 := retained_projection_cut_data C (inC hM hR (q := q)) (inC hM hR (q := q))
        (inC_abs hM hR) (inC_abs hM hR) hBc hC
      have hNorml := retained_projection_inverse_normalize T (blockSiteInverse hG T Dl U) hCl
      have hMid3' := block_inverse_clip_inner_bound hM hR hme heM hD hG U q hq
        (show 0 ≤ a^(-4 : ℤ) * Bsf by positivity) hδ.le hNorml
      have hMid3 : BB (fun u => spacing[u]) (dB S) (J * Cl * J : Op) (nrmD S) (nrmD S) I I Bsf (-4) δ := by
        intro f u
        refine ⟨(hMid3' f u).1, fun hu => ((hMid3' f u).2 hu).trans_eq ?_⟩
        rw [mul_zpow]
        ring
      have hCent := retained_projection_central_terms hG hM hR hme heM hD U q hq l r y p hy hp g hg hs
        hδ.le hB hBg hBc hKd hKc
        (by change 6 * ε S ≤ _; norm_num at hε; linarith only [hε, hδ])
        (hSum _ (by norm_num; linarith only [hδ])) hW hF hFl hDef hMid1 hInv.1 hMid3
      have hExt := retained_projection_exterior_cube_terms hG hM hR hme heM hD U q hq hML l r y p hy hp
        hSide g hg hs hδ.le hB hBg hBc
        (by change 6 * ε S ≤ _; norm_num at hε; linarith only [hε, hδ])
        (hSum _ (by norm_num; linarith only [hδ])) hW hF hFl hC hCl
        (by change 6 * ε T ≤ _; linarith only [hεT, hδ]) (hSumT _ (by linarith only [hδ])) hWT
      let A := 8 * cSum^2 * (S.L : ℝ)^6
      let E := spacing[y]^(retainedProjectionOrder l r) * Real.exp (-(δ / 512 * dB S y p)) * ‖g‖
      let W := Real.exp (-(δ / 512 * gap)) * E
      have hE : 0 ≤ E := by
        dsimp only [E]
        exact mul_nonneg (mul_nonneg (zpow_pos (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)) _).le
          (Real.exp_pos _).le) (norm_nonneg _)
      have hWE : 0 ≤ W := mul_nonneg (Real.exp_pos _).le hE
      have hA (b : ℝ) (hb : 0 ≤ b) (s : ℝ) (hs' : δ / 512 ≤ s) :
          (4 * cSum^2 * (S.L : ℝ)^6) * b * Real.exp (-(s * gap)) * E ≤ A * b * W := by
        have hExp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ gap)))
        have hScale : 4 * cSum^2 * (S.L : ℝ)^6 ≤ A := by
          dsimp only [A]
          gcongr
          norm_num
        dsimp only [W]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_right hScale hb) hExp (Real.exp_pos _).le (by positivity)) hE).trans_eq (by ring)
      have h1 := (norm_le_nrmB _ y hx).trans (hCent.1.trans (hA _ (by positivity) _ (by linarith only [hδ])))
      have h2 := (norm_le_nrmB _ y hx).trans (hCent.2.1.trans (hA _ (by positivity) _ (by linarith only [hδ])))
      have h3 := (norm_le_nrmB _ y hx).trans (hCent.2.2.trans (hA _ (by positivity) _ (by linarith only [hδ])))
      have h4 := (norm_le_nrmB _ y hx).trans (hExt.1.trans_eq (show _ = A * (Bg^2 * Bc) * W by
        dsimp only [A, W, E]; ring))
      have h5 := (norm_le_nrmB _ y hx).trans (hExt.2.trans_eq (show _ = A * Bsf^3 * W by
        dsimp only [A, W, E]; ring))
      have hId := retained_projection_interior_identity hG hM hR hme heM hD U q hq l r
      change ‖(retainedProjectionVariant U P l r - retainedProjectionVariant U Pl l r) g x‖ ≤ _
      rw [hId]
      simp only [LinearMap.sub_apply, LinearMap.add_apply, Pi.sub_apply, Pi.add_apply]
      refine (retained_projection_five_norm _ _ _ _ _ h1 h2 h3 h4 h5).trans ?_
      have hCoef := retained_projection_five_coefficient (δ := δ) hL0 hc hB hCn0
      calc
        _ = (A * (Kd * Bc * Bg) + A * (Bsf * Kc * Bg) + A * (Bsf * Bsf * Kd) +
              A * (Bg^2 * Bc) + A * Bsf^3) * W := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hCoef hWE).trans_eq (by dsimp only [W, E]; ring)
    · rw [ite_eq_right hin]
      simpa only [hRate] using retained_projection_difference_exterior hM hR hq' hML U P hδ.le hB hCn0 hc l r
        (hP l r) y p x hx g hg hs hNear hin

end

end CoreLean.WalkLocal
