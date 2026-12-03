import CoreLean.WalkDirichletScalarInner
import CoreLean.WalkDirichletBlockDifferenceBounds

/-! The middle terms of the localized retained projection. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

open scoped Classical in
private theorem inner_block_geometry {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q) (y : Bp S) (hy : y ∈ inF hM hR (q := q)) :
    let T := cubeT hM hR hq hme heM
    dist (S.ef y.1) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1 ∧
      y.1 ∈ detB T.toDomSeq ∧
      ∀ z : Fine, bc S.toDomSeq z = y.1 →
        dist (S.ef z) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 ∧
          bc T.toDomSeq z = y.1 := by
  dsimp only
  have hynear := inF_near hM hR hq y hy
  refine ⟨hynear, (detB_near_iff hM hR hq hme heM ?_).mpr y.2, ?_⟩
  · linarith [sM_pos (S := S) q.1]
  · intro z hz
    have h : (⟨bc S.toDomSeq z, bc_mem_detB S z⟩ : Bp S) = y := Subtype.ext hz
    have hnear := blkI_ne_near hM hR hq (inF_near hM hR hq) (x := z)
      (by simp [blkI, h, hy])
    exact ⟨hnear, (bc_local_eq hM hR hq hme heM hnear).trans hz⟩

open scoped Classical in
set_option maxHeartbeats 3200000 in
-- The two measuring blocks coincide with their local counterparts.
/-- A differentiated clipped scalar Green bound on two inner determining
blocks, expressed in the spacing and distance of the given sequence. -/
theorem clipped_green_Dfw_inner_values (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α : ℝ}
    (frame : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedScalarFrame T (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T C → U μ z = (cfgX (truncD T C frame.field)).gauge frame.gauge μ z)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hcommT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)))
    (κ : Fin 4) (y₀ : Bp S) (hy₀ : y₀ ∈ inF hM hR (q := q))
    (f : Form) {m : ℝ} (hm : 0 ≤ m)
    (hsupp : ∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc y₀.1) y₀.1 → f z = 0)
    (hf : ∀ z, ‖f z‖ ≤ m) (y : Bp S) (hy : y ∈ inF hM hR (q := q)) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let K := (SequenceAverages.a0 T ^ 2 * Real.sqrt N) * scalarGradientCoeff T N α (dsf0 S)
    nrmB S ((DfwL S U κ * Fl : Op) f) y ≤
      K * aB S y ^ (1 : ℤ) * Real.exp (-(7 / 8 * dsf0 S * dB S y y₀)) * m := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  let K := (SequenceAverages.a0 T ^ 2 * Real.sqrt N) * scalarGradientCoeff T N α (dsf0 S)
  obtain ⟨hy₁, hyT, _⟩ := inner_block_geometry hM hR hme heM hqt y hy
  obtain ⟨_, hy₀T, hsrc⟩ := inner_block_geometry hM hR hme heM hqt y₀ hy₀
  let v : Bp T := ⟨y.1, hyT⟩
  let v₀ : Bp T := ⟨y₀.1, hy₀T⟩
  have hynear : dist (S.ef y.1) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
    linarith [sM_pos (S := S) q.1]
  have hK' : IsUnit (ckern (piD C) (DeltaS T.toDomSeq U (Wf T U))) := by
    have hop : scalarCubeOp hM hR hme heM hD U q = (show Op from DeltaS T.toDomSeq U (Wf T U)) := by
      simp only [scalarCubeOp, dite_eq_left hq]
      rfl
    rwa [hop] at hK
  have hK₀ : 0 ≤ K := by
    have hCg := (consts_nonneg (N := N) frame.estimate).2
    dsimp only [K, scalarGradientCoeff]
    positivity
  have hloc := (clipped_scalar_green_derivative_bounds hG T C U frame hbond hU hcommT hK' κ).1
  have hv := (hloc f v).2 (Finset.mem_univ _)
  have hzero (z : Bp T) (hz : z ≠ v₀) : nrmB T f z = 0 := by
    refine le_antisymm (nrmB_le_of (S := T) le_rfl fun t ht => ?_) (nrmB_nonneg (S := T) f z)
    have hn : t ∉ Blk S.toDomSeq (S.toDomSeq.sc y₀.1) y₀.1 := by
      intro h
      have ht₀ := (hsrc t (bc_of_mem_blk S.toDomSeq y₀.2 h)).2
      exact hz (Subtype.ext ((bc_of_mem_blk T.toDomSeq z.2 ht).symm.trans ht₀))
    rw [hsupp t hn, norm_zero]
  have hA : (DfwL S U κ * Fl : Op) f = Dfw 1 U κ (Fl f) :=
    funext (DfwL_apply S U κ (Fl f))
  change nrmB T (Dfw 1 U κ (Fl f)) v ≤
    K * aB T v ^ (1 : ℤ) * (∑ z : Bp T, Real.exp (-(7 / 8 * dsf0 S * dB T v z)) * nrmB T f z)
    at hv
  rw [Finset.sum_eq_single_of_mem v₀ (Finset.mem_univ _) (fun z _ hz => by rw [hzero z hz, mul_zero])] at hv
  have ha : aB T v = aB S y := by
    unfold aB
    change (S.L : ℝ) ^ T.toDomSeq.sc y.1 = (S.L : ℝ) ^ S.toDomSeq.sc y.1
    rw [sc_near_eq hM hR hqt hme heM hynear]
  have hd : dB S y y₀ ≤ dB T v v₀ := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 y₀.1
  have hδ : 0 ≤ 7 / 8 * dsf0 S := by linarith [dsf0_pos S]
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd hδ))
  change nrmB S ((DfwL S U κ * Fl : Op) f) y ≤
    K * aB S y ^ (1 : ℤ) * Real.exp (-(7 / 8 * dsf0 S * dB S y y₀)) * m
  rw [hA, ← nrmB_local_eq hM hR hqt hme heM hynear y.2 hyT]
  rw [ha] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul he (nrmB_le_of (y := v₀) hm (fun t _ => hf t))
      (nrmB_nonneg (S := T) f v₀) (Real.exp_pos _).le)
    (mul_nonneg hK₀ (zpow_pos (aB_pos S y) (1 : ℤ)).le)).trans_eq (by ring))

open scoped Classical in
set_option maxHeartbeats 4400000 in
-- The backward stencil of an inner block stays inside the clipped cube wherever retained.
/-- The backward-source scalar Green difference on an inner block, in
the block seminorm of the given sequence. -/
theorem block_green_clip_Dbw_inner_values (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hgroup : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hεS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ 7 / 64 * dsf0 S)
    (hεT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S)
    (ν : Fin 4) (y₀ : Bp S) (hy₀ : y₀ ∈ inF hM hR (q := q))
    (f : Form) {m : ℝ} (hm : 0 ≤ m)
    (hsupp : ∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc y₀.1) y₀.1 → f z = 0)
    (hf : ∀ z, ‖f z‖ ≤ m) (y : Bp S) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
    let B := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
      (48 * max 0 (scalarValueCoeff S N (dsf0 S)) * c / (1 - r))
    let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * dsf0 S))
    let E := Real.exp (-(7 / 32 * dsf0 S * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
    nrmB S (((F - Fl) * DbwL S U ν : Op) f) y ≤
      (B * d * Bl * (S.L : ℝ) ^ 2 * E) * aB S y ^ (1 : ℤ) *
        Real.exp (-(7 / 64 * dsf0 S * dB S y y₀)) * m := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let D := S.ef ⁻¹' ΩD
  let F : Op := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  let Q : Op := piF0 hG C
  let g := Dbw 1 U ν f
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
  let B := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
    (48 * max 0 (scalarValueCoeff S N (dsf0 S)) * c / (1 - r))
  let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * dsf0 S))
  let E := Real.exp (-(7 / 32 * dsf0 S * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
  obtain ⟨hnear, hyT, hsrc⟩ := inner_block_geometry hM hR hme heM hqt y₀ hy₀
  have hη := eta_pos (k := S.k) S.Lpos
  have hηs : eta S.L S.k ≤ sM S q.1 := by
    have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hM₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL₁
    have hq₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ hL₁
    unfold sM sp
    push_cast
    exact (le_mul_of_one_le_left hη.le hq₁).trans
      (le_mul_of_one_le_left (by positivity) hM₁)
  have hcover (z : Fine) (hz : z ∈ D) (hgz : g z ≠ 0) : z ∈ C := by
    obtain ⟨v, hv, hd⟩ : ∃ v : Fine, bc S.toDomSeq v = y₀.1 ∧ Blocks.dinf z v ≤ 1 := by
      by_cases h0 : z ∈ Blk S.toDomSeq (S.toDomSeq.sc y₀.1) y₀.1
      · exact ⟨z, bc_of_mem_blk S.toDomSeq y₀.2 h0, by rw [dinf_self'' S]; omega⟩
      by_cases h1 : z - unit _ ν ∈ Blk S.toDomSeq (S.toDomSeq.sc y₀.1) y₀.1
      · refine ⟨_, bc_of_mem_blk S.toDomSeq y₀.2 h1, ?_⟩
        rw [Blocks.dinf_comm]
        exact dinf_sub_unit z ν
      exact (hgz (by simp [g, Dbw, hsupp z h0, hsupp _ h1, Ad])).elim
    have hzv : ‖S.ef z - S.ef v‖ ≤ eta S.L S.k := by
      rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
      exact mul_le_of_le_one_left hη.le (by exact_mod_cast hd)
    have hzn := LocalSpec.dist_le_of_close hzv (hsrc v hv).1
    change z ∈ C
    simp only [C, scalarCubeDir, dite_eq_left hq, Set.mem_inter_iff]
    refine ⟨hz, ?_⟩
    show dist (S.ef z) (cubeC (S := S) hM hR (q := q)) ≤
      (5 + 0 : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i
    have hsum₀ : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
    linarith [sM_pos (S := S) q.1]
  have hCD : C ⊆ D := by
    simp only [C, scalarCubeDir, dite_eq_left hq]
    exact Set.inter_subset_left
  have hproj : piF0 hG D g = Q g := by
    funext z
    change D.indicator (fun v => piProj hG (g v)) z = C.indicator (fun v => piProj hG (g v)) z
    by_cases hzC : z ∈ C
    · rw [Set.indicator_of_mem (hCD hzC), Set.indicator_of_mem hzC]
    · rw [Set.indicator_of_notMem hzC]
      by_cases hzD : z ∈ D
      · have h0 : g z = 0 := not_not.mp fun h => hzC (hcover z hzD h)
        rw [Set.indicator_of_mem hzD, h0]
        simpa using proj_smul hG (0 : ℂ) (0 : Mat)
      · exact Set.indicator_of_notMem hzD _
  have hF : F (Q g) = F g := hproj ▸ (Gp_supp S hG U 1 D _ _ g).2
  have hfT (z : Fine) (hz : bc T.toDomSeq z ≠ y₀.1) : f z = 0 :=
    hsupp z fun h => hz (hsrc z (bc_of_mem_blk S.toDomSeq y₀.2 h)).2
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum_inst S hsum y)
  have hr : r < 1 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hA : (((F - Fl) * DbwL S U ν : Op) f) = F g - Fl g :=
    congrArg (fun v : Form => (F - Fl) v) (funext (DbwL_apply S U ν f))
  change nrmB S (((F - Fl) * DbwL S U ν : Op) f) y ≤
    (B * d * Bl * (S.L : ℝ) ^ 2 * E) * aB S y ^ (1 : ℤ) *
      Real.exp (-(7 / 64 * dsf0 S * dB S y y₀)) * m
  rw [hA]
  refine nrmB_le_of (by dsimp only [B, d, Bl, E]; have := aB_pos S y; positivity) fun x hx => ?_
  have hh := (block_green_clip_Dbw_quantitative hG hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
    hsum hframe hK hsmall hgroup hcomm q hq hU hWS hWT hcommT hεS hεT y₀.1 hyT hnear f hm hf hfT ν ν x).1
  change ‖F (Q g) x - Fl g x‖ ≤ _ at hh
  rw [hF, bc_of_mem_blk S.toDomSeq y.2 hx, sc_of_mem_blk S y.2 hx] at hh
  change ‖F g x - Fl g x‖ ≤ _
  refine hh.trans_eq ?_
  dsimp only [B, d, Bl, E, r, k, c]
  simp only [aB, dB, zpow_one]
  ring

open scoped Classical in
set_option maxHeartbeats 1800000 in
-- The local inverse acts on the same site functions after the two cutoffs.
/-- The clipped block inverse between inner cutoffs, in the given blocks. -/
theorem block_inverse_clip_inner_bound (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      BB (aB T) (dB T) (blockSiteInverse hG T C U) (nrmD T) (nrmD T)
        Finset.univ Finset.univ K (-4) θ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let Cl : Op := blockSiteInverse hG T C U
    let J : Op := hmulL (inC hM hR (q := q))
    BB (aB S) (dB S) (J * Cl * J : Op) (nrmD S) (nrmD S)
      (inF hM hR (q := q)) (inF hM hR (q := q)) K (-4) θ := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  have ht := BB_pre_hmul T (ψ := inC (S := S) hM hR (q := q)) (inC_abs (S := S) hM hR) hK hkernel
  have hs := BB_given_of_local hM hR hqt hme heM
    (inC_near hM hR) (inC_near hM hR) (inC_abs hM hR) hK hθ ht
  intro f y
  exact hs f y

open scoped Classical in
set_option maxHeartbeats 3500000 in
-- The intermediate block orders are one for the right kernel and minus three after the inverse.
/-- Compose the middle operator of the projection with its scalar factors
between the inner cube cutoffs. -/
private theorem projection_inner_chain {q : (WalkBridge.toScales S hM hR).Idx}
    (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (A M R : Op) (Yin : Finset (Bp S))
    {bL bM bR κ ρ c : ℝ} (hbL : 0 ≤ bL) (hbM : 0 ≤ bM) (hbR : 0 ≤ bR) (hρ : 0 ≤ ρ)
    (hκ : ρ / 2 ≤ κ)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c)
    (hA : ∀ (g : Form) (z : Bp S), z ∈ inF hM hR (q := q) → ∀ {m : ℝ}, 0 ≤ m →
      (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → g x = 0) → (∀ x, ‖g x‖ ≤ m) →
      ∀ y ∈ inF hM hR (q := q),
        nrmB S (A g) y ≤ bL * aB S y ^ (1 : ℤ) * Real.exp (-(κ * dB S y z)) * m) :
    let χ := inC hM hR (q := q)
    let J : Op := hmulL χ
    let I := inF hM hR (q := q)
    BB (aB S) (dB S) (J * M * J : Op) (nrmD S) (nrmD S) I I bM (-4) ρ →
    BB (aB S) (dB S) (fun f => hmul χ (Qd S U (R (hmul (blkI S Yin) f))))
      (nrmB S) (nrmD S) I Yin (2 * bR) 1 ρ →
    BB (aB S) (dB S)
      (fun f => hmul (blkI S I) ((A * Qsd S U * (J * M * J) * Qd S U * R) (hmul (blkI S Yin) f)))
      (nrmB S) (nrmB S) I Yin
      (c * (S.L : ℝ) ^ 3 * (2 * bL * (c * (S.L : ℝ) * (bM * (2 * bR))))) (-2) (ρ / 4) := by
  dsimp only
  intro hM₁ hR₁
  let χ := inC hM hR (q := q)
  let J : Op := hmulL χ
  let I := inF hM hR (q := q)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD (f : Form) (y : Bp S) : 0 ≤ nrmD S f y := nrmD_nonneg _ f y
  have hnB (f : Form) (y : Bp S) : 0 ≤ nrmB S f y := nrmB_nonneg f y
  have hd := dB_nonneg S
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hsum4 (y : Bp S) : ∑ z : Bp S, Real.exp (-(1 / 2 * ρ / 2 * dB S y z)) ≤ c :=
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsum y)
  have r1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up S) (aB_dn S) hnB hnD hbM (by positivity) hρ
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show (1 : ℤ).natAbs = 1 by norm_num, Nat.cast_one, one_mul]; linarith)
    hsum4 hM₁ hR₁
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show (1 : ℤ).natAbs = 1 by norm_num, pow_one] at r1
  have l := BB_Qsd_pieces U hWS A hbL I I hA
  have l' := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hκ l
  have r2 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up S) (aB_dn S) hnB hnD (by positivity : 0 ≤ 2 * bL) (by positivity)
    (by positivity : 0 ≤ ρ / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show (-4 + 1 : ℤ).natAbs = 3 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsum y) l' r1
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 4 by ring,
    show (-4 + 1 : ℤ).natAbs = 3 by norm_num, show (1 : ℤ) + (-4 + 1) = -2 by norm_num] at r2
  refine BB_congr (fun f => ?_) r2
  let u := Qd S U (R (hmul (blkI S Yin) f))
  have hJ : J (J u) = J u := by
    change hmul χ (hmul χ u) = hmul χ u
    rw [hmul_hmul]
    congr 1
    funext z
    exact inC_idem hM hR z
  change hmul (blkI S I) (A (Qsd S U (hmul (ptI S I) (hmul χ (M (J (J u))))))) =
    hmul (blkI S I) (A (Qsd S U (hmul χ (M (J u)))))
  rw [hJ, Qsd_ptI_chi' hM hR U]

open scoped Classical in
set_option maxHeartbeats 5500000 in
-- The second term reads the inverse difference and the third reads the scalar source difference.
/-- Block bounds for the second and third mixed-derivative projection
difference terms, on the inner blocks of the retained cube. -/
theorem block_dirichlet_projection_middle_terms_bound (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hgroup : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hεT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (Yin : Finset (Bp S)) (hY : Yin ⊆ inF hM hR (q := q))
    (κ ν : Fin 4) {bCd bCl ρ cSigma : ℝ}
    (hbCd : 0 ≤ bCd) (hbCl : 0 ≤ bCl) (hρ : 0 ≤ ρ) (hρd : ρ ≤ 7 / 64 * dsf0 S)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsumSigma : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ cSigma) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let Cg := blockSiteInverse hG S D U
    let Cl : Op := blockSiteInverse hG T C U
    let J : Op := hmulL (inC hM hR (q := q))
    let I := inF hM hR (q := q)
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
    let B := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
      (48 * max 0 (scalarValueCoeff S N (dsf0 S)) * c / (1 - r))
    let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * dsf0 S))
    let E := Real.exp (-(7 / 32 * dsf0 S * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
    let bL := (SequenceAverages.a0 T ^ 2 * Real.sqrt N) * scalarGradientCoeff T N α (dsf0 S)
    let bG := scalarSourceGradientCoeff S N α C1 C2
    let bD := B * d * Bl * (S.L : ℝ) ^ 2 * E
    let A : Op := DfwL S U κ * Fl
    let V₂ : Op := A * Qsd S U * (J * (Cg - Cl) * J) * Qd S U * (F * DbwL S U ν)
    let V₃ : Op := A * Qsd S U * (J * Cl * J) * Qd S U * ((F - Fl) * DbwL S U ν)
    let b (bM bR : ℝ) := cSigma * (S.L : ℝ) ^ 3 * (2 * bL * (cSigma * (S.L : ℝ) * (bM * (2 * bR))))
    BB (aB S) (dB S) (J * (Cg - Cl) * J : Op) (nrmD S) (nrmD S) I I bCd (-4) ρ →
    BB (aB T) (dB T) (blockSiteInverse hG T C U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ bCl (-4) ρ →
    BB (aB S) (dB S) (fun f => hmul (blkI S I) (V₂ (hmul (blkI S Yin) f)))
      (nrmB S) (nrmB S) I Yin (b bCd bG) (-2) (ρ / 4) ∧
    BB (aB S) (dB S) (fun f => hmul (blkI S I) (V₃ (hmul (blkI S Yin) f)))
      (nrmB S) (nrmB S) I Yin (b bCl bD) (-2) (ρ / 4) := by
  dsimp only
  intro hCd hCl
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let F : Op := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  let Cg := blockSiteInverse hG S D U
  let Cl : Op := blockSiteInverse hG T C U
  let A : Op := DfwL S U κ * Fl
  let R₂ : Op := F * DbwL S U ν
  let R₃ : Op := (F - Fl) * DbwL S U ν
  let I := inF hM hR (q := q)
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
  let B := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
    (48 * max 0 (scalarValueCoeff S N (dsf0 S)) * c / (1 - r))
  let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * dsf0 S))
  let E := Real.exp (-(7 / 32 * dsf0 S * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
  let bL := (SequenceAverages.a0 T ^ 2 * Real.sqrt N) * scalarGradientCoeff T N α (dsf0 S)
  let bG := scalarSourceGradientCoeff S N α C1 C2
  let bD := B * d * Bl * (S.L : ℝ) ^ 2 * E
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum_inst S hsum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hr : r < 1 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hbG : 0 ≤ bG := by dsimp only [bG, scalarSourceGradientCoeff]; positivity
  have hbD : 0 ≤ bD := by dsimp only [bD, B, d, Bl, E]; positivity
  obtain ⟨frame, hbond⟩ := hframe q hq
  have hbL : 0 ≤ bL := by
    have := (consts_nonneg (N := N) frame.estimate).2
    dsimp only [bL, scalarGradientCoeff]
    positivity
  have hεS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ 7 / 64 * dsf0 S := by
    linarith only [hε, hρ, hρd]
  have hκ : ρ / 2 ≤ 7 / 8 * dsf0 S := by linarith [dsf0_pos S]
  have hA (g : Form) (z : Bp S) (hz : z ∈ I) {m : ℝ}
      (hm : 0 ≤ m) (hs : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → g x = 0)
      (hf : ∀ x, ‖g x‖ ≤ m) (y : Bp S) (hy : y ∈ I) :
      nrmB S (A g) y ≤ bL * aB S y ^ (1 : ℤ) * Real.exp (-(7 / 8 * dsf0 S * dB S y z)) * m :=
    clipped_green_Dfw_inner_values hM hR hme heM hD hG U q hq frame hbond hgroup
      (hcommT q hq) (hK q hq) κ z hz g hm hs hf y hy
  have hright₂ (g : Form) : R₂ g = F (Dbw 1 U ν g) := congrArg F (funext (DbwL_apply S U ν g))
  have hR₂ : BB (aB S) (dB S) R₂ (nrmB S) (nrmB S) Finset.univ Finset.univ bG 1 (7 / 64 * dsf0 S) := by
    intro g y
    simpa only [hright₂, bG, F, D] using
      block_scalar_green_Dbw_kernel hG hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
        hsum hframe hK hsmall hgroup hcomm hU hWS hWT hcommT hεS hεT ν g y
  have hR₃' (g : Form) (z : Bp S) (hz : z ∈ Yin) {m : ℝ}
      (hm : 0 ≤ m) (hs : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → g x = 0)
      (hf : ∀ x, ‖g x‖ ≤ m) (y : Bp S) (_ : y ∈ Finset.univ) :
      nrmB S (R₃ g) y ≤ bD * aB S y ^ (1 : ℤ) * Real.exp (-(7 / 64 * dsf0 S * dB S y z)) * m :=
    block_green_clip_Dbw_inner_values hM hR hme heM hD hG U hM3 hC10 hC1 hC20 hC2
      hsum hframe hK hsmall hgroup hcomm q hq hU hWS (hWT q hq) (hcommT q hq)
      hεS (hεT q hq) ν z (hY hz) g hm hs hf y
  have hR₃ : BB (aB S) (dB S) (fun f => R₃ (hmul (blkI S Yin) f)) (nrmB S) (nrmB S)
      Finset.univ Yin bD 1 (7 / 64 * dsf0 S) :=
    BB_congr (fun f => by funext x; simp [hmul, blkI])
      (BB_src_pieces R₃ hbD Finset.univ Yin hR₃')
  have hright (R : Op) {b : ℝ} (hb : 0 ≤ b)
      (hkernel : BB (aB S) (dB S) (fun f => R (hmul (blkI S Yin) f)) (nrmB S) (nrmB S)
        Finset.univ Yin b 1 (7 / 64 * dsf0 S)) :
      BB (aB S) (dB S) (fun f => hmul (inC hM hR (q := q)) (Qd S U (R (hmul (blkI S Yin) f))))
        (nrmB S) (nrmD S) I Yin (2 * b) 1 ρ := by
    have hRq := BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y)
      (fun y _ => mul_nonneg hb (zpow_pos (aB_pos S y) _).le) hρd hkernel
    exact BB_hmul_out' S (inC_abs hM hR)
      (BB_diag_left (by norm_num : (0 : ℝ) ≤ 2) (Qd_le S U hWS) hRq (nrmD_nonneg S))
  exact ⟨projection_inner_chain hM hR U hWS A (Cg - Cl) R₂ Yin hbL hbCd hbG hρ hκ hε hsumSigma
      hA hCd (hright R₂ hbG (BB_blk_in hbG hR₂)),
    projection_inner_chain hM hR U hWS A Cl R₃ Yin hbL hbCl hbD hρ hκ hε hsumSigma
      hA (block_inverse_clip_inner_bound hM hR hme heM hD hG U q hq hbCl hρ hCl) (hright R₃ hbD hR₃)⟩

open scoped Classical in
set_option maxHeartbeats 4900000 in
-- The three-defect comparison supplies the actual middle coefficient of the second term.
/-- The middle projection-difference bounds with the scalar comparison
coefficient for the localized block-inverse difference. -/
theorem block_dirichlet_projection_middle_terms_of_scalar_comparison (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hgroup : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hεT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (Yin : Finset (Bp S)) (hY : Yin ⊆ inF hM hR (q := q))
    (κ ν : Fin 4) {bX bXl bC bCl δ cSigma cT : ℝ}
    (hbX : 0 ≤ bX) (hbXl : 0 ≤ bXl) (hbC : 0 ≤ bC) (hbCl : 0 ≤ bCl)
    (hδ : 0 ≤ δ) (hδd : δ ≤ 7 / 64 * dsf0 S)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hεloc : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      4 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hsumSigma : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 8 / 8 * dB S y z)) ≤ cSigma)
    (hsumS : (S.toContSeq).r1 (7 / 64) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsumT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (T.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let Cg := blockSiteInverse hG S D U
    let Cl : Op := blockSiteInverse hG T C U
    let J : Op := hmulL (inC hM hR (q := q))
    let I := inF hM hR (q := q)
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
    let B := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
      (48 * max 0 (scalarValueCoeff S N (dsf0 S)) * c / (1 - r))
    let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * dsf0 S))
    let E := Real.exp (-(7 / 32 * dsf0 S * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
    let bL := (SequenceAverages.a0 T ^ 2 * Real.sqrt N) * scalarGradientCoeff T N α (dsf0 S)
    let bG := scalarSourceGradientCoeff S N α C1 C2
    let bD := B * d * Bl * (S.L : ℝ) ^ 2 * E
    let A : Op := DfwL S U κ * Fl
    let V₂ : Op := A * Qsd S U * (J * (Cg - Cl) * J) * Qd S U * (F * DbwL S U ν)
    let V₃ : Op := A * Qsd S U * (J * Cl * J) * Qd S U * ((F - Fl) * DbwL S U ν)
    let b (bM bR : ℝ) := cSigma * (S.L : ℝ) ^ 3 * (2 * bL * (cSigma * (S.L : ℝ) * (bM * (2 * bR))))
    let large := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3
    let r₁ := cT * (S.L : ℝ) ^ 4 * (bXl * (bCl * Real.exp (-(δ / 2 * large))))
    let r₂ := cSigma * (S.L : ℝ) ^ 4 * (blockMiddleCoeff S T N α C1 C2 * bCl)
    let r₃ := cSigma * (S.L : ℝ) ^ 4 * (bX * bCl)
    let bCd := cSigma * (bC * r₁) + cSigma * (bC * r₂) +
      cSigma * (bC * r₃) * Real.exp (-(δ / 16 * large))
    IsUnit (ckern (piB S hG D) (Mop F (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    IsUnit (ckern (piB T hG C) (Mop Fl (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    BB (aB S) (dB S) (blockSiteOp hG S D U) (nrmD S) (nrmD S)
      Finset.univ Finset.univ bX 4 δ →
    BB (aB T) (dB T) (blockSiteOp hG T C U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ bXl 4 (δ / 2) →
    BB (aB S) (dB S) Cg (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) (δ / 2) →
    BB (aB T) (dB T) (blockSiteInverse hG T C U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ bCl (-4) δ →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ / 8 * dB T y z)) ≤ cT) →
    let ρ := δ / 8
    BB (aB S) (dB S) (fun f => hmul (blkI S I) (V₂ (hmul (blkI S Yin) f)))
      (nrmB S) (nrmB S) I Yin (b bCd bG) (-2) (ρ / 4) ∧
    BB (aB S) (dB S) (fun f => hmul (blkI S I) (V₃ (hmul (blkI S Yin) f)))
      (nrmB S) (nrmB S) I Yin (b bCl bD) (-2) (ρ / 4) := by
  dsimp only
  intro hGinv hLinv hX hXl hC hCl hsumL
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let ρ := δ / 8
  let large := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3
  let r₁ := cT * (S.L : ℝ) ^ 4 * (bXl * (bCl * Real.exp (-(δ / 2 * large))))
  let r₂ := cSigma * (S.L : ℝ) ^ 4 * (blockMiddleCoeff S T N α C1 C2 * bCl)
  let r₃ := cSigma * (S.L : ℝ) ^ 4 * (bX * bCl)
  let bCd := cSigma * (bC * r₁) + cSigma * (bC * r₂) +
    cSigma * (bC * r₃) * Real.exp (-(δ / 16 * large))
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρd : ρ ≤ 7 / 64 * dsf0 S := by
    dsimp only [ρ]
    linarith only [hδ, hδd]
  have hεS : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 7 / 32 * dsf0 S := by
    linarith only [hε, hδ, hδd, dsf0_pos S]
  have hεS' : 4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 4 := by
    linarith only [hε, hδ]
  have hsumG (y : Bp S) : ∑ z : Bp S, Real.exp (-(δ / 16 * dB S y z)) ≤ cSigma := by
    refine (Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr ?_).trans (hsumSigma y)
    have hl := mul_nonneg hδ (dB_nonneg S y z)
    linarith only [hl]
  have hcSigma : 0 ≤ cSigma := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumSigma ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hcT : 0 ≤ cT := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumL ⟨bc T.toDomSeq 0, bc_mem_detB T 0⟩)
  have hbM : 0 ≤ blockMiddleCoeff S T N α C1 C2 := by
    let k := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
    have hr : 48 * max 0 k * c < 1 := by
      by_cases hk : 0 ≤ k
      · simpa only [max_eq_right hk] using hsmall
      · simp [max_eq_left (le_of_not_ge hk)]
    have hden : 0 < 1 - 48 * max 0 k * c := sub_pos.mpr hr
    have hcs : 0 ≤ (S.toContSeq).c1 (7 / 64) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
    have hct : 0 ≤ (T.toContSeq).c1 (7 / 16) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
    dsimp only [blockMiddleCoeff]
    positivity
  have hbCd : 0 ≤ bCd := by dsimp only [bCd, r₁, r₂, r₃]; positivity
  have hCd := block_inverse_clip_difference_of_scalar_comparison hM hR hme heM hD hG U hM3
    hC10 hC1 hC20 hC2 hsum (fun i hi => ⟨(hframe i hi).choose⟩) hK hsmall hcomm q hq hU hWS
    (hWT q hq) (hcommT q hq) hεS hsumS hsumT hbX hbXl hbC hbCl hδ hδd
    hGinv hLinv hX hXl hC hCl hεS' hεloc hsumG hsumL
  have hCl' := BB_rate_mono (dB_nonneg T) (nrmD_nonneg T)
    (δ' := ρ)
    (fun y _ => mul_nonneg hbCl (zpow_pos (aB_pos T y) _).le)
    (by dsimp only [ρ]; linarith only [hδ]) hCl
  exact block_dirichlet_projection_middle_terms_bound hM hR hme heM hD hG U hM3 hC10 hC1 hC20 hC2
    hsum hframe hK hsmall hgroup hcomm hU hWS hWT hcommT hεT q hq Yin hY κ ν
    hbCd hbCl hρ hρd hε hsumSigma hCd hCl'

end WalkLocal
end CoreLean
