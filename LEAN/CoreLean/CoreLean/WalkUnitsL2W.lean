/-
`lem:walk-units`(iv) on the blocks of the given sequence, for the factors `F = h_□G'_□h_□` and `E = K'(h_□)G'_□h_□`
of the walks, in the block `L²` norms (BALABAN_CORE.tex, `lem:walk-cube`(i), (ii), `lem:walk-units`(iv)).

* `sc_ge_of_near`, `ptsQ_scale`: the points of `ptsQ` have scales in `[j(□) - 1, j(□) + 1]`;
* `ptsQ_T`: a point of `ptsQ` is a point of the local sequence, with the same scale;
* `EL`, `EL_apply`: `E` as a linear map; `E_gauge_hs`: the factor `E` of the given sequence at `𝐔` and `E` of the
  local sequence at `V` have the same Hilbert–Schmidt norms (the argument `Ad_u⁻¹μ` at `V`);
* `units_iv_F`, `units_iv_E`: the block `L²` bounds.
-/
import CoreLean.WalkUnitsL2S

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `E = K'(h)G'h` as a linear map. -/
def EL (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (ΩD : Set (Site (SequenceAverages.N0 T))) (h : Site (SequenceAverages.N0 T) → ℝ) :
    Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) :=
  hmulL h ∘ₗ DeltaS T.toDomSeq U W ∘ₗ Gp' T.toDomSeq U W ΩD ∘ₗ hmulL h -
    DeltaS T.toDomSeq U W ∘ₗ hmulL h ∘ₗ Gp' T.toDomSeq U W ΩD ∘ₗ hmulL h

lemma EL_apply (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (ΩD : Set (Site (SequenceAverages.N0 T))) (h : Site (SequenceAverages.N0 T) → ℝ)
    (v : Site (SequenceAverages.N0 T) → Mat) (x : Site (SequenceAverages.N0 T)) :
    EL T U W ΩD h v x = commE T.toDomSeq U W h x (Gp' T.toDomSeq U W ΩD (hmul h v)) := rfl

/-- `E = K'(h)G'h` as a linear map whose application is the commutator expression by definition. -/
def EL2 (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (ΩD : Set (Site (SequenceAverages.N0 T))) (h : Site (SequenceAverages.N0 T) → ℝ) :
    Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) where
  toFun v := fun x => commE T.toDomSeq U W h x (Gp' T.toDomSeq U W ΩD (hmul h v))
  map_add' v w := by
    funext x
    have e1 : hmul h (v + w) = hmul h v + hmul h w := map_add (hmulL h) v w
    have e2 : hmul h (Gp' T.toDomSeq U W ΩD (hmul h v) + Gp' T.toDomSeq U W ΩD (hmul h w)) =
        hmul h (Gp' T.toDomSeq U W ΩD (hmul h v)) + hmul h (Gp' T.toDomSeq U W ΩD (hmul h w)) :=
      map_add (hmulL h) _ _
    simp only [commE, e1, map_add, Pi.add_apply, e2, smul_add]
    abel
  map_smul' c v := by
    funext x
    have e1 : hmul h (c • v) = c • hmul h v := map_smul (hmulL h) c v
    have e2 : hmul h (c • Gp' T.toDomSeq U W ΩD (hmul h v)) = c • hmul h (Gp' T.toDomSeq U W ΩD (hmul h v)) :=
      map_smul (hmulL h) c _
    simp only [commE, e1, map_smul, Pi.smul_apply, e2, RingHom.id_apply, smul_sub]
    rw [smul_comm]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
/-- **Near the centre of `□` the scales are at least `j - 1`.** -/
lemma sc_ge_of_near {x : Site (SequenceAverages.N0 S)}
    (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1) : (q.1 : ℕ) ≤ (S.toDomSeq).sc x + 1 := by
  rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h0 | h1
  · omega
  have hm := near_mem_prev hR (isWalkCube_of_InD hM hR hq) h1 hx
  have := ((S.toDomSeq).mem_iff x ((q.1 : ℕ) - 1)).1 (S.mem_toDomSeq_Ω.2 hm)
  omega

include hq in
/-- **The scales of the points of `ptsQ`.** -/
lemma ptsQ_scale (hM3 : 3 ≤ S.mM) {z : Site (SequenceAverages.N0 S)} (hz : z ∈ ptsQ hM hR (q := q)) :
    (q.1 : ℕ) ≤ (S.toDomSeq).sc z + 1 ∧ (S.toDomSeq).sc z ≤ (q.1 : ℕ) + 1 := by
  obtain ⟨-, x, hx, -⟩ := Finset.mem_filter.1 hz
  have hn := near_of_ptsQ hM hR hq hM3 hz hx
  have hs := sM_pos (S := S) q.1
  have h1 := sc_ge_of_near hM hR hq (x := x) (by linarith)
  have h2 := sc_le_of_near hM hR hq (x := x) (by linarith)
  rw [← hx, sc_bc]; exact ⟨h1, h2⟩

include hq in
/-- **A point of `ptsQ` is a point of the local sequence**, with the same scale. -/
lemma ptsQ_T (hM3 : 3 ≤ S.mM) {z : Site (SequenceAverages.N0 S)} (hz : z ∈ ptsQ hM hR (q := q)) :
    z ∈ detB (cubeT hM hR hq hme heM).toDomSeq ∧
      (cubeT hM hR hq hme heM).toDomSeq.sc z = S.toDomSeq.sc z := by
  set D := cubeLoc hM hR hme heM (r := 0) hq
  have hWc := isWalkCube_of_InD hM hR hq
  have hsM := sM_pos (S := S) q.1
  obtain ⟨-, x0, hx0, -⟩ := Finset.mem_filter.1 hz
  have hP : bc S.toDomSeq x0 ∈ ptsQ hM hR (q := q) := hx0 ▸ hz
  have hsc : (D.toSeqDom).toDomSeq.sc x0 = S.toDomSeq.sc x0 :=
    sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc x0
      ((near_of_ptsQ hM hR hq hM3 hP rfl).trans (by push_cast; linarith)) n
  have hbc : bc (D.toSeqDom).toDomSeq x0 = z := by
    have : bc (D.toSeqDom).toDomSeq x0 = bc S.toDomSeq x0 := by unfold bc; rw [hsc]; rfl
    exact this.trans hx0
  refine ⟨hbc ▸ Finset.mem_image.2 ⟨x0, Finset.mem_univ _, rfl⟩, ?_⟩
  have h1 : (D.toSeqDom).toDomSeq.sc z = (D.toSeqDom).toDomSeq.sc x0 := by
    have := sc_bc (D.toSeqDom).toDomSeq x0
    rwa [hbc] at this
  have h2 : S.toDomSeq.sc z = S.toDomSeq.sc x0 := by rw [← hx0, sc_bc]
  exact h1.trans (hsc.trans h2.symm)

set_option maxHeartbeats 3200000 in
/-- **The factor `E` at `𝐔` and at `V` have the same Hilbert–Schmidt norms** at a site of the Dirichlet domain where the
scales agree (the chain of `factor_U`). -/
theorem E_gauge_hs [NeZero N] (D : LocalSpec S) (ΩD : Set (Site (SequenceAverages.N0 S)))
    (U V : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hGp : Gp' (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) ΩD =
      SFCov.AdL0 D.toSeqDom u * Gp' (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) ΩD *
        SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹))
    (hDl : piD (N := N) (n := SequenceAverages.N0 D.toSeqDom) ΩD * DeltaS (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) =
      piD (N := N) (n := SequenceAverages.N0 D.toSeqDom) ΩD *
        DeltaS (D.toSeqDom).toDomSeq (V.gauge u) (Wf D.toSeqDom (V.gauge u)))
    (hDg : DeltaS (D.toSeqDom).toDomSeq (V.gauge u) (Wf D.toSeqDom (V.gauge u)) * SFCov.AdL0 D.toSeqDom u =
      SFCov.AdL0 D.toSeqDom u * DeltaS (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V))
    (h : Site (SequenceAverages.N0 S) → ℝ) {x : Site (SequenceAverages.N0 S)}
    (hsc : (D.toSeqDom).toDomSeq.sc x = S.toDomSeq.sc x) (hxD : x ∈ ΩD) (μ : Site (SequenceAverages.N0 S) → Mat) :
    hs2 (commE S.toDomSeq U (Wf S U) h x (Gp' (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) ΩD (hmul h μ))) =
      hs2 (commE (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) h x (Gp' (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) ΩD
        (hmul h (SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) μ)))) := by
  have e1 := commE_local D U h hsc (Gp' (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) ΩD (hmul h μ))
  have e2 := commE_piD (D.toSeqDom).toDomSeq (D.toSeqDom).toDomSeq U (V.gauge u) (Wf D.toSeqDom U)
    (Wf D.toSeqDom (V.gauge u)) ΩD hDl h hxD (Gp' (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) ΩD (hmul h μ))
  have e3 : Gp' (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) ΩD (hmul h μ) =
      SFCov.AdL0 D.toSeqDom u (Gp' (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) ΩD
        (SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) (hmul h μ))) := by
    rw [hGp]; rfl
  have e4 := commE_gauge (S := D.toSeqDom) V (V.gauge u) (Wf D.toSeqDom V) (Wf D.toSeqDom (V.gauge u)) u hDg h x
    (Gp' (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) ΩD (SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) (hmul h μ)))
  have e5 := e1.trans (e2.trans ((congrArg (commE (D.toSeqDom).toDomSeq (V.gauge u) (Wf D.toSeqDom (V.gauge u)) h x)
    e3).trans e4))
  rw [e5, ← hs_sq, ← hs_sq, hs_Ad_unitary (hu x)]
  exact congrArg (fun w => hs w ^ 2) (congrArg (commE (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) h x)
    (congrArg (Gp' (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) ΩD) (hmul_AdL0 (S := D.toSeqDom) _ h μ).symm))

/-- The indicator of the block of `y`. -/
def indB {n : ℕ} [NeZero n] (Sd : Blocks.DomSeq n) (y : Site n) : Site n → ℝ :=
  fun x => if x ∈ Blk Sd (Sd.sc y) y then 1 else 0

lemma hmul_indB {n : ℕ} [NeZero n] (Sd : Blocks.DomSeq n) (y : Site n) (v : Site n → Mat) :
    ∑ x, hs2 (hmul (indB Sd y) v x) = ∑ x ∈ Blk Sd (Sd.sc y) y, hs2 (v x) := by
  classical
  rw [← l2_ind (Blk Sd (Sd.sc y) y) v]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hmul, indB, indF]
  split_ifs <;> simp

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iv), `F` on the blocks of the given sequence**: for `y ∈ ptsQ` and `μ` with `‖μ‖_{2,Δ(z)} ≤ ν_z`,
`‖Fμ‖_{2,Δ(y)} ≤ Σ_{z ∈ ptsQ} C_*e^{4δ}L²a_{j(y)}²e^{-δd(y, z)}ν_z`. -/
theorem units_iv_F [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q),
      Real.sqrt (∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc z) z, hs2 (μ x')) ≤ ν z) :
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (FU hM hR hq hme heM U μ x)) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (Csc (cubeT hM hR hq hme heM) N * Real.exp (2 * δ) * Real.exp (2 * δ) *
          (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y)) * (Real.exp (-(δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set V := cfgX (truncD T ΩD B)
  set h := hW S hM hR q
  set FV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := FL T V (Wf T V) ΩD h
  have hδ := H.hδ0
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hCs : (0 : ℝ) ≤ Csc T N := by unfold Csc; positivity
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  have hsy := ptsQ_scale hM hR hq hM3 hy
  have hK : 0 ≤ Csc T N * Real.exp (2 * δ) * Real.exp (2 * δ) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) := by
    positivity
  refine S_level_L2 hM hR hq hme heM u hu (FU hM hR hq hme heM U) FV hK hδ.le
    (fun μ' x _ => ?_) (fun x _ l l' hll => ?_) (fun z hz l hl => ?_) μ ν hν0 hν
  · -- the gauge transformation
    have e := congrFun (FL_gauge (T := T) ΩD U V u hGp h μ') x
    calc hs2 (FU hM hR hq hme heM U μ' x) = hs2 (Ad (u x) (FV (SFCov.AdL0 T (fun z => (u z)⁻¹) μ') x)) :=
          congrArg hs2 e
      _ = _ := by rw [← hs_sq, ← hs_sq, hs_Ad_unitary (hu x)]
  · -- the locality
    have hm : hmul h l = hmul h l' := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · simp only [hmul, hll z ⟨z, by rw [dinf_self'' S z]; omega, hz⟩]
    exact congrArg (fun w => hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w) x) hm
  · -- the frame bound
    obtain ⟨hzT, hscz⟩ := ptsQ_T hM hR hq hme heM hM3 hz
    have hsz := ptsQ_scale hM hR hq hM3 hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hgs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → indB S.toDomSeq y x = 0 := fun x hx => by
      rw [hscy] at hx; simp only [indB]; exact if_neg hx
    have hgb : ∀ x, |indB S.toDomSeq y x| ≤ 1 := fun x => by simp only [indB]; split_ifs <;> simp
    have hb := L2_F H h hh1 hyT hzT (indB S.toDomSeq y) zero_le_one hgs hgb hlT
    rw [hscy, hscz] at hb
    refine le_trans (le_of_eq (congrArg Real.sqrt (hmul_indB S.toDomSeq y (FV l)).symm)) (hb.trans ?_)
    have hpz : (S.L : ℝ) ^ (S.toDomSeq).sc z ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (S.toDomSeq).sc y := by
      rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
    have hp2 : (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) = (S.L : ℝ) ^ (S.toDomSeq).sc y * (S.L : ℝ) ^ (S.toDomSeq).sc y := by
      rw [two_mul, pow_add]
    rw [hp2]
    have hs0 := Real.sqrt_nonneg (∑ x, hs2 (l x))
    have hE := (Real.exp_pos (-(δ * T.dF y z))).le
    have hpy : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := by positivity
    have := mul_le_mul_of_nonneg_left hpz
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpy (Real.exp_pos (2 * δ)).le) hE)
        (mul_nonneg hCs (Real.exp_pos (2 * δ)).le)) hs0)
    show (S.L : ℝ) ^ (S.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z)) * 1 *
        (Csc T N * Real.exp (2 * δ) * ((S.L : ℝ) ^ (S.toDomSeq).sc z * Real.sqrt (∑ x, hs2 (l x)))) ≤ _
    nlinarith [this]

include hq in
/-- **The oscillation of `h_□` on a block**: `|h(x) - h(x')| ≤ m₁a_{j(y)}` on `Δ(y)`. -/
lemma hW_osc {C1 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq) {x x' : Site (SequenceAverages.N0 S)}
    (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) (hx' : x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y) :
    |hW S hM hR q x - hW S hM hR q x'| ≤ mh1 hM hR (q := q) C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y := by
  have heta := eta_pos (k := S.k) S.Lpos
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hs0 := (WalkBridge.toScales S hM hR).s_pos q.1
  refine (hW_lip S hM hR hC10 hC1 q x x').trans ?_
  have d1 := dinf_le_half S hx
  have d2 := dinf_le_half S hx'
  have ht := Blocks.dinf_triangle x y x'
  rw [Blocks.dinf_comm y x'] at ht
  have hh : (2 * Blocks.half S.L ((S.toDomSeq).sc y) + 1 : ℝ) = (S.L : ℝ) ^ (S.toDomSeq).sc y := by
    exact_mod_cast Blocks.two_half_add_one S.L_odd _
  have e1 : (Blocks.dinf x x' : ℝ) ≤ Blocks.dinf x y + Blocks.dinf x' y := by exact_mod_cast ht
  have e2 : (Blocks.dinf x y : ℝ) ≤ Blocks.half S.L ((S.toDomSeq).sc y) := by exact_mod_cast d1
  have e3 : (Blocks.dinf x' y : ℝ) ≤ Blocks.half S.L ((S.toDomSeq).sc y) := by exact_mod_cast d2
  have hd : (Blocks.dinf x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := by linarith
  have hK : 0 ≤ (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 := by positivity
  calc (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * ((Blocks.dinf x x' : ℝ) * eta S.L S.k)
      ≤ (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 *
          ((S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd heta.le) hK
    _ = _ := by simp only [mh1]; ring

/-- The uniform constant of the factor `E` in the block `L²` norms. -/
def KE2 (S : SeqDom) (C1 C2 : ℝ) (N : ℕ) : ℝ :=
  (60 * (S.L : ℝ) ^ 2 * (776 * max C1 3 * S.L + 3) + 4 * (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 4 +
    4 * N * (776 * max C1 3 * S.L + 3) * S.L) / (S.L : ℝ) ^ S.mM

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iv), `E` on the blocks of the given sequence**: for `y ∈ ptsQ` and `μ` with `‖μ‖_{2,Δ(z)} ≤ ν_z`,
`‖Eμ‖_{2,Δ(y)} ≤ Σ_{z ∈ ptsQ} C_*e^{4δ}K_E e^{-δd(y, z)}ν_z` with `K_E = O(L⁴/L^{m_M})`. -/
theorem units_iv_E [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hDl : piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) =
      piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM)
            ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)))
    (hDg : DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM)
            ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)) *
        SFCov.AdL0 (cubeT hM hR hq hme heM) u =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))))
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q),
      Real.sqrt (∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc z) z, hs2 (μ x')) ≤ ν z) :
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (commE S.toDomSeq U (Wf S U) (hW S hM hR q) x
        (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
          (hmul (hW S hM hR q) μ)))) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (Csc (cubeT hM hR hq hme heM) N * Real.exp (2 * δ) * Real.exp (2 * δ) *
          KE2 S C1 C2 N) * (Real.exp (-(δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set D := cubeLoc hM hR hme heM (r := 0) hq
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set V := cfgX (truncD T ΩD B)
  set h := hW S hM hR q
  set m1 := mh1 hM hR (q := q) C1
  set m2 := mh2 hM hR (q := q) C1 C2
  have hδ := H.hδ0
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hm1 : ∀ μ' z, |h (z + unit _ μ') - h z| ≤ m1 ∧ |h (z - unit _ μ') - h z| ≤ m1 := fun μ' z =>
    hW_first hM hR hC10 hC1 q z μ'
  have hm2 : ∀ μ' z, |h (z + unit _ μ') + h (z - unit _ μ') - 2 * h z| ≤ m2 := fun μ' z =>
    hW_second hM hR hC10 hC1 hC20 hC2 q z μ'
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hm20 : 0 ≤ m2 := (abs_nonneg _).trans (hm2 0 y)
  have hCs : (0 : ℝ) ≤ Csc T N := by unfold Csc; positivity
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  have hsy := ptsQ_scale hM hR hq hM3 hy
  have hyS : y ∈ detB S.toDomSeq := (Finset.mem_filter.1 hy).1
  set m3 := m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y
  have hm3 : 0 ≤ m3 := by positivity
  have hKE : 0 ≤ KE2 S C1 C2 N := by unfold KE2; positivity
  have hK : 0 ≤ Csc T N * Real.exp (2 * δ) * Real.exp (2 * δ) * KE2 S C1 C2 N := by positivity
  set EV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := EL2 T V (Wf T V) ΩD h
  set EU : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
    ((WalksG.Kp (DeltaC S U) (hC h) * GC hM hR hme heM U q * hC h :
      (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat)) :
        Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
  have hEU : ∀ μ' x, EU μ' x = commE S.toDomSeq U (Wf S U) h x (Gp' T.toDomSeq U (Wf T U) ΩD (hmul h μ')) := by
    intro μ' x
    have := Efac_apply hM hR hme heM U q μ' x
    rw [GC_apply hM hR hme heM U hq] at this
    exact this
  have key := S_level_L2 hM hR hq hme heM u hu EU EV hK hδ.le (y := y)
    (fun μ' x hx => ?_) (fun x _ l l' hll => ?_) (fun z hz l hl => ?_) μ ν hν0 hν
  · refine le_of_eq_of_le ?_ key
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun x _ => by rw [hEU])
  · -- the gauge transformation
    have hbx : bc S.toDomSeq x = y := bc_of_mem_blk S.toDomSeq hyS hx
    have hWc := isWalkCube_of_InD hM hR hq
    have hsM := sM_pos (S := S) q.1
    have hsc : (D.toSeqDom).toDomSeq.sc x = S.toDomSeq.sc x :=
      sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc x
        ((near_of_ptsQ hM hR hq hM3 hy hbx).trans (by push_cast; linarith)) n
    have hxD : x ∈ ΩD := ptsQ_mem_cubeD hM hR hq hme heM hM3 hy hbx
    rw [hEU]
    exact E_gauge_hs D ΩD U V u hu hGp hDl hDg h hsc hxD μ'
  · -- the locality
    have hm : hmul h l = hmul h l' := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · simp only [hmul, hll z ⟨z, by rw [dinf_self'' S z]; omega, hz⟩]
    exact congrArg (fun w => commE T.toDomSeq V (Wf T V) h x (Gp' T.toDomSeq V (Wf T V) ΩD w)) hm
  · -- the frame bound
    obtain ⟨hzT, hscz⟩ := ptsQ_T hM hR hq hme heM hM3 hz
    have hsz := ptsQ_scale hM hR hq hM3 hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hgs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → indB S.toDomSeq y x = 0 := fun x hx => by
      rw [hscy] at hx; simp only [indB]; exact if_neg hx
    have hgb : ∀ x, |indB S.toDomSeq y x| ≤ 1 := fun x => by simp only [indB]; split_ifs <;> simp
    have hh3 : ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ x' ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        |h x - h x'| ≤ m3 := fun x hx x' hx' => by
      rw [hscy] at hx hx'
      exact hW_osc hM hR hq hC10 hC1 hyS hx hx'
    have hb := L2_E H h hh1 hm1 hm2 hm3 hyT hzT hh3 (indB S.toDomSeq y) zero_le_one hgs hgb hlT
    rw [hscy, hscz] at hb
    refine le_trans (le_of_eq (congrArg Real.sqrt (hmul_indB S.toDomSeq y (EV l)).symm)) (hb.trans ?_)
    -- the uniform constant
    set jy := (S.toDomSeq).sc y
    set jz := (S.toDomSeq).sc z
    have hq1 : jz ≤ (q.1 : ℕ) + 1 := hsz.2
    have hm1z : m1 * (S.L : ℝ) ^ jz ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM :=
      mh1_le hM hR q C1 hq1
    have hm2z : m2 * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) ≤
        (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM := mh2_le hM hR q C1 C2 hC20 le_rfl
    have hpp : (S.L : ℝ) ^ jy * (S.L : ℝ) ^ jz ≤ (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
    have hm2' : m2 * ((S.L : ℝ) ^ jy * (S.L : ℝ) ^ jz) ≤
        (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM :=
      (mul_le_mul_of_nonneg_left hpp hm20).trans hm2z
    have hjy : (S.L : ℝ) ^ jy ≠ 0 := by positivity
    have hCE : (4 * (15 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) + 4 * N * ((S.L : ℝ) ^ jy)⁻¹ * m3) * (S.L : ℝ) ^ jz ≤
        KE2 S C1 C2 N := by
      have e : (4 * (15 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) + 4 * N * ((S.L : ℝ) ^ jy)⁻¹ * m3) * (S.L : ℝ) ^ jz =
          60 * S.L * (m1 * (S.L : ℝ) ^ jz) + 4 * (m2 * ((S.L : ℝ) ^ jy * (S.L : ℝ) ^ jz)) +
            4 * N * (m1 * (S.L : ℝ) ^ jz) := by
        simp only [m3]; field_simp; ring
      rw [e]
      unfold KE2
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have h1 := mul_le_mul_of_nonneg_left hm1z (by positivity : (0 : ℝ) ≤ 60 * S.L)
      have h2 := mul_le_mul_of_nonneg_left hm2' (by norm_num : (0 : ℝ) ≤ 4)
      have h3 := mul_le_mul_of_nonneg_left hm1z (by positivity : (0 : ℝ) ≤ 4 * N)
      have eK : (60 * (S.L : ℝ) ^ 2 * (776 * max C1 3 * S.L + 3) +
          4 * (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 4 +
          4 * N * (776 * max C1 3 * S.L + 3) * S.L) / (S.L : ℝ) ^ S.mM =
          60 * S.L * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) +
            4 * ((1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM) +
            4 * N * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) := by ring
      rw [eK]
      linarith
    have hs0 := Real.sqrt_nonneg (∑ x, hs2 (l x))
    have hE := (Real.exp_pos (-(δ * T.dF y z))).le
    have hX : 0 ≤ 1 * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z)) * (Csc T N * Real.exp (2 * δ)) * Real.sqrt (∑ x, hs2 (l x)) := by
      positivity
    calc (4 * (15 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) + 4 * N * ((S.L : ℝ) ^ jy)⁻¹ * m3) *
          (1 * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z))) *
          (Csc T N * Real.exp (2 * δ) * ((S.L : ℝ) ^ jz * Real.sqrt (∑ x, hs2 (l x))))
        = ((4 * (15 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) + 4 * N * ((S.L : ℝ) ^ jy)⁻¹ * m3) * (S.L : ℝ) ^ jz) *
            (1 * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z)) * (Csc T N * Real.exp (2 * δ)) *
              Real.sqrt (∑ x, hs2 (l x))) := by ring
      _ ≤ KE2 S C1 C2 N * (1 * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z)) * (Csc T N * Real.exp (2 * δ)) *
              Real.sqrt (∑ x, hs2 (l x))) := mul_le_mul_of_nonneg_right hCE hX
      _ = _ := by ring

end WalkLocal
end CoreLean

end
