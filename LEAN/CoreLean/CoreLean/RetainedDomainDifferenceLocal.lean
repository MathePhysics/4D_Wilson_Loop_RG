module

public import CoreLean.RetainedDomainDifferenceEstimates

@[expose] public section

/-! The local sources for the domain-difference resolvent estimates. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SequenceAverages
  SequenceOperators RelativeAverage CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" p "]" => (SequenceAverages.a0 S * aB S p)
set_option quotPrecheck false in
local notation "blk[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

/-- The local value and signed source bounds at the small-field
rate, expressed with the physical operator of the walk cube. -/
def RetainedDomainDifferenceLocalBounds (G : GaugeGroup N)
    (U : Config N (SequenceAverages.N0 S)) (F : Op) (δ Bsf : ℝ) : Prop :=
  ∀ (y p : Bp S) (g : Form), (∀ z, g z ∈ G.lieC) →
    (∀ z ∉ blk[p], g z = 0) → ∀ m : ℝ, 0 ≤ m → (∀ z, ‖g z‖ ≤ m) →
    ∀ x ∈ blk[y],
    let W := Bsf * m * Real.exp (-(δ * dB S y p))
    ‖F g x‖ ≤ spacing[y]^2 * W ∧
      ∀ b μ, ‖F (physicalScalarDifference S U b μ g) x‖ ≤ spacing[y] * W

set_option maxHeartbeats 1800000 in
/-- The value and signed source estimates pass from a small-field
completion to the actual local operator. The input compression only
reads the first differences in the retained domain. -/
theorem retained_domain_difference_local_bounds
    {ΩD : Set (Tor (ellT S.L S.mT))} (U U₀ V : Config N (SequenceAverages.N0 S))
    {δ β ε Bsf Bβ B'₀ B'β : ℝ}
    (hConc : ScalarPhysicalPropagatorClaims hG ΩD U₀ V δ β ε Bsf Bβ B'₀ B'β)
    (hAgree : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = V i x)
    (hEq : Gp S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) =
      Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)) :
    RetainedDomainDifferenceLocalBounds G U
      (Gp S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD)) δ Bsf := by
  classical
  intro y p g hg hgs m hm hgm x hx
  let F := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
  let D := S.ef ⁻¹' ΩD
  rw [hEq]
  refine ⟨(hConc.pointwise y p x hx g m hm hg hgs hgm).1.trans_eq (by ring), ?_⟩
  intro b μ
  let K : Fin 4 → Form := Pi.single μ g
  have hKs (ν : Fin 4) (z : Fine) (hz : z ∉ blk[p]) : K ν z = 0 := by
    by_cases h : ν = μ
    · subst ν
      simp [K, hgs z hz]
    · simp [K, Pi.single_eq_of_ne h]
  have hKG (ν : Fin 4) (z : Fine) : K ν z ∈ G.lieC := by
    by_cases h : ν = μ
    · subst ν
      simpa only [K, Pi.single_eq_same] using hg z
    · have hzero : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
      simpa only [K, Pi.single_eq_of_ne h, Pi.zero_apply] using hzero
  have hKn (ν : Fin 4) (z : Fine) : ‖K ν z‖ ≤ m := by
    by_cases h : ν = μ
    · subst ν
      simpa only [K, Pi.single_eq_same] using hgm z
    · simpa only [K, Pi.single_eq_of_ne h, Pi.zero_apply, norm_zero] using hm
  have hDivergence : physicalScalarDivergence S V b K = physicalScalarDifference S V b μ g := by
    unfold physicalScalarDivergence
    rw [Finset.sum_eq_single_of_mem μ (Finset.mem_univ _) (fun ν _ h => by
      have h0 : K ν = 0 := by simp only [K, Pi.single_eq_of_ne h]
      rw [h0, map_zero])]
    rw [show K μ = g from Pi.single_eq_same _ _]
  have hSrc := (hConc.sourcePointwise y p x hx b b μ K m hm hKG hKn).1 hKs
  rw [hDivergence] at hSrc
  have hIn (z : Fine) (hz : z ∈ D) :
      physicalScalarDifference S U b μ g z = physicalScalarDifference S V b μ g z := by
    have hstart := hAgree μ z (mem_nearD_of_mem hz)
    have hz' : z - unit _ μ ∈ nearD S D := ⟨z, hz, dinf_sub_unit z μ⟩
    have hback := hAgree μ (z - unit _ μ) hz'
    rw [physicalScalarDifference_apply, physicalScalarDifference_apply]
    cases b <;> simp [Dfw, Dbw, Config.val, hstart, hback]
  have hComp : piF0 hG D (physicalScalarDifference S U b μ g) =
      piF0 hG D (physicalScalarDifference S V b μ g) := by
    funext z
    change D.indicator (fun t => piProj hG (physicalScalarDifference S U b μ g t)) z =
      D.indicator (fun t => piProj hG (physicalScalarDifference S V b μ g t)) z
    by_cases hz : z ∈ D
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hIn z hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  have hFin (f : Form) : F (piF0 hG D f) = F f := (Gp_supp S hG V 1 D _ _ f).2
  have hFsrc := congrArg (fun f : Form => F f) hComp
  rw [hFin, hFin] at hFsrc
  change ‖F (physicalScalarDifference S U b μ g) x‖ ≤ _
  rw [hFsrc]
  exact hSrc.trans_eq (by ring)

/-- Local separation supplies both the row-sum constant and the
inverse-spacing comparison used with a signed source. -/
theorem retained_domain_difference_local_summation {δ : ℝ} (hδ : 0 < δ)
    (hSep : S.toContSeq.r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ δ / 2 ∧
      ∀ y : Bp S, (∑ z : Bp S, Real.exp (-(δ / 2 * dB S y z))) ≤
        projectionSummationConstant S δ := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hlog := Real.log_nonneg hL
  have h := hSep
  change max 1 ((16 * Real.log S.L + 4) / ((1 / 4) * (δ / 4))) ≤
    ((S.R * S.L ^ S.mM : ℕ) : ℝ) at h
  have hR := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 4) * (δ / 4))).mp
    (le_max_right _ _ |>.trans h)
  refine ⟨(div_le_iff₀ S.RMS_pos).mpr ?_, ?_⟩
  · have hpos := mul_nonneg hδ.le S.RMS_pos.le
    nlinarith only [hR, hlog, hpos]
  · intro y
    have hSep' : S.toContSeq.r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      refine le_trans ?_ hSep
      unfold Summation.ContSeq.r1
      exact max_le_max le_rfl (div_le_div_of_nonneg_left (by
        change 0 ≤ 16 * Real.log S.L + 4
        linarith) (by positivity) (by linarith only [hδ]))
    have hsum := S.summation_fine (α := 1 / 2) (δ := δ) (by norm_num) hδ hSep' y.2
    rw [show (1 / 2 : ℝ) * δ = δ / 2 by ring] at hsum
    change (∑ z : Bp S, Real.exp (-(δ / 2 * S.dF y.1 z.1))) ≤ _
    rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(δ / 2 * S.dF y.1 z)))]
    refine hsum.trans ?_
    change (2 : ℝ)^21 * (S.L : ℝ)^8 * Real.exp (2 * ((1 / 2 : ℝ) * δ)) *
      ((1 / 2 : ℝ) * δ)⁻¹ ^ 4 ≤ 2^85 * (S.L : ℝ)^8 * Real.exp (2 * δ) * δ⁻¹ ^ 4
    rw [mul_inv, inv_pow]
    have hE : Real.exp (2 * ((1 / 2 : ℝ) * δ)) ≤ Real.exp (2 * δ) :=
      Real.exp_le_exp.mpr (by linarith only [hδ])
    calc
      _ = (2 : ℝ)^25 * (S.L : ℝ)^8 * Real.exp (2 * ((1 / 2 : ℝ) * δ)) * δ⁻¹ ^ 4 := by
        ring
      _ ≤ _ := by
        rw [← inv_pow]
        gcongr <;> norm_num

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5800 in
/-- Local block estimates and the local separation supply the three
normalized profiles used by the retained resolvent comparison. -/
theorem retained_domain_difference_local_profiles
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {δ Bsf : ℝ} (hδ : 0 < δ) (hB : 0 ≤ Bsf) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let Fq := Gp T hG (fun _ => True) logM U 1 C
    T.toContSeq.r1 (1 / 4) (δ / 4) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    RetainedDomainDifferenceLocalBounds (S := T) G U Fq δ Bsf →
    ∀ (p : Bp S), p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 1 →
      ∀ (g : Form), (∀ z, g z ∈ G.lieC) → (∀ z ∉ blk[p], g z = 0) →
      RetainedDomainDifferenceLocalProfiles hG hM hR hme heM hD U q hq
        δ Bsf (projectionSummationConstant S δ) p g := by
  intro T C Fq hSep hLocal p hp g hg hgs
  let aj := sp S.L S.k q.1
  let cSum := projectionSummationConstant S δ
  let s (z : Fine) := a0 S * (S.L : ℝ)^T.toDomSeq.sc z
  let M := Bsf * ‖g‖
  let hqt := inD_of_inDdir S hM hR hD hq
  have htL : T.L = S.L := rfl
  have htA : a0 T = a0 S := rfl
  have hLS : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hPos (z : Fine) : 0 < s z := mul_pos (a0_pos S) (pow_pos hLp _)
  have hpPos : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨hRatio, hSum⟩ := retained_domain_difference_local_summation (S := T) hδ hSep
  have hc : projectionSummationConstant T δ = cSum := by
    unfold cSum projectionSummationConstant
    rw [htL]
  have hp3 := tcube_mono S q.1 (cubeC hM hR (q := q)) (by decide : 1 ≤ 3) hp
  have hGeom := retained_walk_cube_local_geometry hM hR hme heM hqt ΩD
  have hbp : bc T.toDomSeq p.1 = p.1 := (hGeom.block p.1 hp3).trans (bc_of_detB S p.2)
  let pT : Bp T := ⟨p.1, hbp ▸ bc_mem_detB T p.1⟩
  have hps : T.toDomSeq.sc p.1 = S.toDomSeq.sc p.1 := hGeom.scale p.1 hp3
  have hpsp : a0 T * aB T pT = spacing[p] := by
    change a0 T * (T.L : ℝ)^T.toDomSeq.sc p.1 = a0 S * (S.L : ℝ)^S.toDomSeq.sc p.1
    rw [htA, htL, hps]
  have hBlock : Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1 = blk[p] := by
    have h := hGeom.blockSites p.1 hp3
    change Blk T.toDomSeq (T.toDomSeq.sc p.1) (bc T.toDomSeq p.1) =
      Blk S.toDomSeq (S.toDomSeq.sc p.1) (bc S.toDomSeq p.1) at h
    rw [hbp, bc_of_detB S p.2] at h
    exact h
  have hLoc (z : Fine) :
      ‖Fq g z‖ ≤ s z ^ 2 * (M * Real.exp (-(δ * T.dF (bc T.toDomSeq z) p.1))) ∧
      ∀ b μ, ‖Fq (physicalScalarDifference S U b μ g) z‖ ≤
        s z * (M * Real.exp (-(δ * T.dF (bc T.toDomSeq z) p.1))) := by
    let zT : Bp T := ⟨bc T.toDomSeq z, bc_mem_detB T z⟩
    have hspace : a0 T * aB T zT = s z := by
      change a0 T * (T.L : ℝ)^T.toDomSeq.sc (bc T.toDomSeq z) = _
      erw [sc_bc T.toDomSeq (show Site (SequenceAverages.N0 T) from z), htL, htA]
    have hgs' (w : Fine) (hw : w ∉ Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : g w = 0 :=
      hgs w (by rwa [hBlock] at hw)
    have hg' := hLocal zT pT g hg hgs' ‖g‖ (norm_nonneg g) (norm_le_pi_norm g) z (mem_blk_bc T z)
    refine ⟨hg'.1.trans_eq ?_, fun b μ => (hg'.2 b μ).trans_eq ?_⟩
    · rw [hspace]
      dsimp only [dB, zT, pT, M]
    · rw [hspace]
      dsimp only [dB, zT, pT, M]
  have hDecay {r : ℝ} (hr : 0 ≤ r) (z : Fine) :
      Real.exp (-(r * T.dF (bc T.toDomSeq z) p.1)) ≤
      Real.exp (-(r * S.dF (bc T.toDomSeq z) p.1)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hGeom.distance _ _) hr))
  have hInv (z : Fine) : (s z)⁻¹ ≤ (S.L : ℝ) * spacing[p]⁻¹ *
      Real.exp (δ / 2 * T.dF (bc T.toDomSeq z) p.1) := by
    have h := (pow_sc_le_dF T p.1 (bc T.toDomSeq z)).2
    erw [sc_bc T.toDomSeq (show Site (SequenceAverages.N0 T) from z),
      T.dF_comm p.1 (bc T.toDomSeq z)] at h
    have hd := T.dF_nonneg (bc T.toDomSeq z) p.1
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hRatio hd)
    have h' := h.trans (mul_le_mul_of_nonneg_left he (by positivity))
    calc
      _ = (a0 T)⁻¹ * ((T.L : ℝ)^T.toDomSeq.sc z)⁻¹ := by dsimp only [s]; rw [htL, htA, mul_inv]
      _ ≤ (a0 T)⁻¹ * ((T.L : ℝ) * ((T.L : ℝ)^T.toDomSeq.sc p.1)⁻¹ *
          Real.exp (δ / 2 * T.dF (bc T.toDomSeq z) p.1)) :=
        mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr (a0_pos T).le)
      _ = _ := by rw [htL, htA, hps]; dsimp only [aB]; rw [mul_inv]; ring
  refine ⟨fun z => (hLoc z).1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hDecay hδ.le z) hM₀) (sq_nonneg _)), ?_, ?_⟩
  · intro b μ z
    let d := T.dF (bc T.toDomSeq z) p.1
    let B := (S.L : ℝ) * spacing[p]⁻¹
    have he : (s z) * (M * Real.exp (-(δ * d))) =
        s z^2 * (M * ((s z)⁻¹ * Real.exp (-(δ * d)))) := by
      field_simp [(hPos z).ne']
    refine ((hLoc z).2 b μ).trans ?_
    change s z * (M * Real.exp (-(δ * d))) ≤ _
    rw [he]
    have hm : 0 ≤ B * M :=
      mul_nonneg (mul_nonneg hLp.le (inv_nonneg.mpr hpPos.le)) hM₀
    have hr : (s z)⁻¹ * Real.exp (-(δ * d)) ≤ B * Real.exp (-(δ / 2 * d)) := by
      refine (mul_le_mul_of_nonneg_right (hInv z) (Real.exp_pos _).le).trans_eq ?_
      dsimp only [B, d]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hM₀) (sq_nonneg _)).trans ?_
    have hE := hDecay (show 0 ≤ δ / 2 by positivity) z
    have hWeight := mul_le_mul_of_nonneg_left hE hm
    convert mul_le_mul_of_nonneg_left hWeight (sq_nonneg (s z)) using 1 <;>
      dsimp only [B, M, d] <;> ring
  · intro z
    let zT : Bp T := ⟨bc T.toDomSeq z, bc_mem_detB T z⟩
    let B (y : Bp T) := Bsf * (a0 T * aB T y)^2
    let A := Bsf * (S.L * aj)^2 * ‖g‖
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hFqG (x : Site (SequenceAverages.N0 T)) : Fq g x ∈ G.lieC := by
      let Ct : Set (Site (SequenceAverages.N0 T)) := C
      have hFix := congrFun (Gp_supp T hG U 1 C (fun _ => True) logM g).1 x
      change Ct.indicator (fun u => piProj hG (Fq g u)) x = Fq g x at hFix
      by_cases hx : x ∈ Ct
      · erw [Set.indicator_of_mem hx] at hFix
        exact hFix ▸ proj_mem hG _
      · erw [Set.indicator_of_notMem hx] at hFix
        exact hFix ▸ (G.lieCSubmodule hG).zero_mem
    have hFqBlock :
        nrmB T (Fq (Fq g)) zT ≤ B zT *
          ∑ v : Bp T, Real.exp (-(δ * dB T zT v)) * nrmB T (Fq g) v := by
      have h := retained_domain_difference_sum_kernel (S := T) (G := G) Fq (2 * δ) B
        (by intro y; dsimp only [B]; positivity) (fun y p' f hf hfs m hm hfm x hx => by
          have hv := (hLocal y p' f hf hfs m hm hfm x hx).1
          simp only [show 2 * δ / 2 = δ by ring]
          exact hv.trans_eq (by dsimp only [B]; ring)) (Fq g) hFqG zT
      simpa only [show 2 * δ / 2 = δ by ring] using h
    have hMax (v : Bp T) : a0 T * aB T v ≤ S.L * aj := by
      have hv := sc_cube_le_succ hM hR hqt hme heM v.1
      change a0 T * (T.L : ℝ)^T.toDomSeq.sc v.1 ≤ (S.L : ℝ) * aj
      rw [htL, htA]
      calc
        _ ≤ a0 S * (S.L : ℝ)^((q.1 : ℕ) + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLS hv) (a0_pos S).le
        _ = _ := by dsimp only [aj, sp]; rw [pow_succ]; ring
    have hInner (v : Bp T) : nrmB T (Fq g) v ≤ A * Real.exp (-(δ * dB T v pT)) := by
      refine nrmB_le_of (by positivity) fun u hu => ?_
      have hv := (hLoc u).1
      have hbc : bc T.toDomSeq u = v.1 := bc_of_mem_blk T.toDomSeq v.2 hu
      have hs : s u = a0 T * aB T v := by
        dsimp only [s, aB]
        rw [htA, htL, sc_of_mem_blk T v.2 hu]
      rw [hs] at hv
      change ‖Fq g u‖ ≤ A * Real.exp (-(δ * T.dF v.1 p.1))
      have hw := congrArg (fun zz : Site (SequenceAverages.N0 T) => T.dF zz p.1) hbc
      rw [hw] at hv
      refine hv.trans ?_
      have hS : 0 ≤ a0 T * aB T v := mul_nonneg (a0_pos T).le (aB_pos T v).le
      calc
        _ ≤ (S.L * aj)^2 * (M * Real.exp (-(δ * T.dF v.1 p.1))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS (hMax v) 2) (by positivity)
        _ = _ := by dsimp only [A, M]; ring
    have hWeight : ∑ v : Bp T, Real.exp (-(δ * dB T zT v)) * nrmB T (Fq g) v ≤
        A * Real.exp (-(δ / 2 * dB T zT pT)) * cSum := by
      let W := A * Real.exp (-(δ / 2 * dB T zT pT))
      have hTerm (v : Bp T) : Real.exp (-(δ * dB T zT v)) * nrmB T (Fq g) v ≤
          W * Real.exp (-(δ / 2 * dB T zT v)) := by
        have hChain := exp_chain_far (ρ := δ) (ρ' := δ) (Mt := 0) hδ.le le_rfl
          (T.dF_nonneg zT.1 v.1) (T.dF_nonneg v.1 pT.1) (T.dF_triangle zT.1 v.1 pT.1)
          (T.dF_nonneg v.1 pT.1)
        simp only [sub_self, zero_mul, neg_zero, Real.exp_zero, one_mul] at hChain
        calc
          _ ≤ Real.exp (-(δ * dB T zT v)) * (A * Real.exp (-(δ * dB T v pT))) :=
            mul_le_mul_of_nonneg_left (hInner v) (Real.exp_pos _).le
          _ = A * (Real.exp (-(δ * dB T zT v)) * Real.exp (-(δ * dB T v pT))) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left hChain hA).trans_eq (by dsimp only [W, dB]; ring)
      calc
        _ ≤ ∑ v : Bp T, W * Real.exp (-(δ / 2 * dB T zT v)) := Finset.sum_le_sum fun v _ => hTerm v
        _ = W * ∑ v : Bp T, Real.exp (-(δ / 2 * dB T zT v)) := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left ((hSum zT).trans_eq hc) (by dsimp only [W]; positivity)
    have hzspace : a0 T * aB T zT = s z := by
      change a0 T * (T.L : ℝ)^T.toDomSeq.sc (bc T.toDomSeq z) = _
      erw [sc_bc T.toDomSeq (show Site (SequenceAverages.N0 T) from z), htL, htA]
    have hBound := (norm_le_nrmB (Fq (Fq g)) zT (mem_blk_bc T z)).trans
      (hFqBlock.trans (mul_le_mul_of_nonneg_left hWeight (by dsimp only [B]; positivity)))
    refine hBound.trans ?_
    dsimp only [B]
    rw [hzspace]
    have hc₀ : 0 ≤ cSum := by dsimp only [cSum, projectionSummationConstant]; positivity
    have hlp : (S.L : ℝ)^2 ≤ (S.L : ℝ)^4 := pow_le_pow_right₀ hLS (by decide)
    have hE := hDecay (show 0 ≤ δ / 2 by positivity) z
    calc
      _ = s z^2 * ((cSum * (S.L : ℝ)^2 * Bsf^2 * aj^2 * ‖g‖) *
          Real.exp (-(δ / 2 * T.dF (bc T.toDomSeq z) p.1))) := by
        dsimp only [zT, pT, dB, A]
        rw [mul_pow]
        ring
      _ ≤ _ := by gcongr

end

end CoreLean.WalkLocal
