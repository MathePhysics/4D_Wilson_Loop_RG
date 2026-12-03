import CoreLean.WalkVectorDirichletGreenFirstL2

/-! Undifferentiated Hilbert–Schmidt bounds on the original blocks. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks VecUnits WalkBridge PartitionUnity BlockCalc
  SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)

set_option maxHeartbeats 2400000 in
/-- The local value row, with one physical spacing at each block. -/
theorem clipped_vector_value_row_l2 (U : Config N (SequenceAverages.N0 S)) (P : Op)
    {ρ C : ℝ} (hC : 0 ≤ C) (hP : ClippedVectorL2Kernel S U P ρ C)
    (y p : Bp S) (h : Fine → ℝ) (hh : ∀ x, |h x| ≤ 1)
    (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let s := SequenceAverages.a0 S
    n2 (restr (↑(block(y.1)) : Set Fine) (HL h (P (HL h J)))) ≤
      (s * aB S y) * (s * aB S p) * (C * Real.exp (4 * ρ)) *
        Real.exp (-(ρ * S.dF y.1 p.1)) * n2 J := by
  classical
  let Y := block(y.1)
  let g (x : Fine) : ℝ := if x ∈ Y then 1 else 0
  have hWt : IsWt (↑Y : Set Fine) g 1 := by
    constructor
    · intro x hx
      change x ∉ Y at hx
      simp [g, hx]
    · intro x
      dsimp only [g]
      split_ifs <;> norm_num
  have hRestr (f : Forms) : HL g f = restr (↑Y : Set Fine) f := by
    funext i x
    by_cases hx : x ∈ Y <;> simp [g, HL_apply, hmul, restr, hx]
  have h0 : SuppIn (↑(block(p.1)) : Set Fine) (0 : Forms) := fun _ _ _ => rfl
  have hV := (hP.single U P y.2 p.2 0 0 (HL h J) 0 (HL_supp h hJ) h0 g (by norm_num) hWt).1
  simp only [map_zero, add_zero, n2_zero, mul_one, hRestr] at hV
  have hIn : n2 (HL h J) ≤ n2 J := by simpa only [one_mul] using n2_HL_le h zero_le_one hh J
  have hOut := n2_restr_site_smul Y (fun x => (h x : ℂ)) (P (HL h J)) zero_le_one
    (fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hh x)
  rw [one_mul] at hOut
  refine hOut.trans (hV.trans ?_)
  let B := SequenceAverages.a0 S ^ 2 * C * Real.exp (4 * ρ) * aB S y * aB S p *
    Real.exp (-(ρ * S.dF y.1 p.1))
  have hB : 0 ≤ B := by
    have := aB_pos S y
    have := aB_pos S p
    dsimp only [B]
    positivity
  calc
    _ = B * n2 (HL h J) := by dsimp only [B, aB]; ring
    _ ≤ B * n2 J := mul_le_mul_of_nonneg_left hIn hB
    _ = _ := by dsimp only [B]; ring

set_option maxHeartbeats 3700000 in
/-- The cutoff value row on the original block lattice. -/
theorem vector_dirichlet_factor_value_l2 (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) (q : (WalkBridge.toScales S hM hR).Idx)
    {ρ σ C : ℝ} (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (hC : 0 ≤ C)
    (hKernel : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C)
    (y p : Bp S) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let s := SequenceAverages.a0 S
    n2 (restr (↑(block(y.1)) : Set Fine) (HL h (P (HL h J)))) ≤
      if y ∈ ptsB hM hR q then
        (s * aB S y) * (s * aB S p) * (C * Real.exp (4 * ρ)) *
          Real.exp (-(σ * S.dF y.1 p.1)) * n2 J
      else 0 := by
  classical
  let P := vectorCubeGreen hM hR hme heM hD hG U q
  let h := hWDir S hM hR hD q
  let s := SequenceAverages.a0 S
  let K := (s * aB S y) * (s * aB S p) * (C * Real.exp (4 * ρ))
  let W := K * Real.exp (-(σ * S.dF y.1 p.1)) * n2 J
  let Y := block(y.1)
  have hK : 0 ≤ K := by
    have := SequenceAverages.a0_pos S
    have := aB_pos S y
    have := aB_pos S p
    dsimp only [K]
    positivity
  have hW : 0 ≤ W := by have := n2_nonneg J; dsimp only [W]; positivity
  change n2 (restr (↑Y : Set Fine) (HL h (P (HL h J)))) ≤ if y ∈ ptsB hM hR q then W else 0
  by_cases hTouch : ∃ x ∈ Y, h x ≠ 0
  swap
  · have he : restr (↑Y : Set Fine) (HL h (P (HL h J))) = 0 := by
      funext i x
      by_cases hx : x ∈ Y
      · have hz : h x = 0 := by by_contra hn; exact hTouch ⟨x, hx, hn⟩
        simp [restr, hx, HL_apply, hmul, hz]
      · simp [restr, hx]
    rw [he, n2_zero]
    split_ifs
    · exact hW
    · exact le_rfl
  obtain ⟨x, hx, hn⟩ := hTouch
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra he
    exact hn (by simp [h, hWDir, Domains.hpu, he])
  have hy : y ∈ ptsB hM hR q := by
    have he : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = y :=
      Subtype.ext (bc_of_mem_blk S.toDomSeq y.2 hx)
    exact he ▸ dir_cutoff_block_mem hM hR hD hn
  rw [ite_eq_left hy]
  by_cases hp : p ∈ ptsB hM hR q
  swap
  · have he : HL h J = 0 := by
      funext i x
      by_cases hx : x ∈ block(p.1)
      · have hz : h x = 0 := by
          by_contra hn
          have he : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = p :=
            Subtype.ext (bc_of_mem_blk S.toDomSeq p.2 hx)
          exact hp (he ▸ dir_cutoff_block_mem hM hR hD hn)
        simp [HL_apply, hmul, hz]
      · simp [HL_apply, hmul, hJ i x hx]
    rw [he, map_zero, map_zero]
    have h0 : n2 (restr (↑Y : Set Fine) (0 : Forms)) = 0 := by
      rw [n2_restr_finset]
      simp [hs2, ntr]
    rwa [h0]
  obtain ⟨yT, hyT, hay, hYT⟩ := stencil_block_copy hM hR hme heM hD hM3 q hq y ((mem_ptsB hM hR).mp hy)
  obtain ⟨pT, hpT, hap, hpB⟩ := stencil_block_copy hM hR hme heM hD hM3 q hq p ((mem_ptsB hM hR).mp hp)
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let VT : Config N (SequenceAverages.N0 T) := U
  let PT : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := P
  let hT : Site (SequenceAverages.N0 T) → ℝ := h
  let YT : Finset Fine := Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1
  have hSub : Y ⊆ YT := hYT
  have hh (x : Site (SequenceAverages.N0 T)) : |hT x| ≤ 1 := by
    have hh := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S (show Fine from x))
    change 0 ≤ h (show Fine from x) ∧ h (show Fine from x) ≤ 1 at hh
    exact (abs_of_nonneg hh.1).trans_le hh.2
  have hJT : SuppIn (↑(Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : Set (Site (SequenceAverages.N0 T))) J :=
    fun i t ht => hJ i t fun hx => ht (hpB t hx)
  have key := clipped_vector_value_row_l2 VT PT hC (hKernel hq) yT pT hT hh J hJT
  change n2 (restr (↑YT : Set Fine) (HL h (P (HL h J)))) ≤
    (s * aB T yT) * (s * aB T pT) * (C * Real.exp (4 * ρ)) *
      Real.exp (-(ρ * T.dF yT.1 pT.1)) * n2 J at key
  rw [hay, hap] at key
  refine ((n2_restr_mono hSub _).trans key).trans ?_
  have hd : S.dF y.1 p.1 ≤ T.dF yT.1 pT.1 := by
    rw [hyT, hpT]
    exact dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 p.1
  have he : Real.exp (-(ρ * T.dF yT.1 pT.1)) ≤ Real.exp (-(σ * S.dF y.1 p.1)) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hd hσ,
      mul_le_mul_of_nonneg_right hσρ (T.dF_nonneg yT.1 pT.1)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK) (n2_nonneg _)

set_option maxHeartbeats 2300000 in
/-- Sum the cutoff value rows on the original blocks. -/
theorem vector_dirichlet_first_approx_value_l2
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM) {ρ σ C : ℝ}
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (hC : 0 ≤ C)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C)
    (y p : Bp S) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let s := SequenceAverages.a0 S
    n2 (restr (↑(block(y.1)) : Set Fine) (WalkIdentities.G0 H F J)) ≤
      48 * ((s * aB S y) * (s * aB S p) * (C * Real.exp (4 * ρ)) *
        Real.exp (-(σ * S.dF y.1 p.1)) * n2 J) := by
  classical
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let s := SequenceAverages.a0 S
  let W := (s * aB S y) * (s * aB S p) * (C * Real.exp (4 * ρ)) *
    Real.exp (-(σ * S.dF y.1 p.1)) * n2 J
  let Y := (↑(block(y.1)) : Set Fine)
  have hW : 0 ≤ W := by
    have := n2_nonneg J
    have := SequenceAverages.a0_pos S
    have := aB_pos S y
    have := aB_pos S p
    dsimp only [W]
    positivity
  have hTerm (q : (WalkBridge.toScales S hM hR).Idx) :
      n2 (restr Y ((H q * F q * H q) J)) ≤ if y ∈ ptsB hM hR q then W else 0 :=
    vector_dirichlet_factor_value_l2 hM hR hme heM hD hG U hM3 q hσ hσρ hC (hKernel q) y p J hJ
  have hSplit : restr Y (WalkIdentities.G0 H F J) =
      ∑ q, restr Y ((H q * F q * H q) J) := by
    rw [WalkIdentities.G0, LinearMap.sum_apply]
    funext i x
    simp only [restr, Finset.sum_apply]
    split_ifs <;> simp
  change n2 (restr Y (WalkIdentities.G0 H F J)) ≤ 48 * W
  rw [hSplit]
  refine (Finset.le_sum_of_subadditive (fun v : Forms => n2 v) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum fun q _ => hTerm q).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (((Finset.univ.filter fun q : (WalkBridge.toScales S hM hR).Idx =>
      y ∈ ptsB hM hR q).card : ℕ) : ℝ) ≤ 48 := by exact_mod_cast card_ptsB_le hM hR hM3 y
  exact mul_le_mul_of_nonneg_right hc hW


set_option maxHeartbeats 2300000 in
/-- The value of the first approximation after cancellation of the
intermediate source spacing against the Neumann profile. -/
theorem vector_dirichlet_first_approx_value_l2_profile
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM) {ρ σ τ C B c : ℝ}
    (hτ : 0 ≤ τ) (hτσ : 2 * τ ≤ σ) (hσρ : σ ≤ ρ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C)
    (y p₀ : Bp S) (hsum : ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (J : Forms) (hJ : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) J) ≤
      (SequenceAverages.a0 S * aB S p)⁻¹ * B * Real.exp (-(τ * S.dF p.1 p₀.1))) :
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let s := SequenceAverages.a0 S
    n2 (restr (↑(block(y.1)) : Set Fine) (WalkIdentities.G0 H F J)) ≤
      ((s * aB S y) * (48 * C * Real.exp (4 * ρ))) * c * B *
        Real.exp (-(τ * S.dF y.1 p₀.1)) := by
  classical
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let s := SequenceAverages.a0 S
  let K := (s * aB S y) * (48 * C * Real.exp (4 * ρ))
  let G₀ := WalkIdentities.G0 H F
  let Bk (p : Bp S) : Set Fine := ↑(block(p.1))
  let Jb (p : Bp S) := restr (Bk p) J
  let E := Real.exp (-(τ * S.dF y.1 p₀.1))
  have hK : 0 ≤ K := by have := SequenceAverages.a0_pos S; have := aB_pos S y; dsimp only [K]; positivity
  have hs := SequenceAverages.a0_pos S
  have hσ : 0 ≤ σ := by linarith only [hτ, hτσ]
  have hpart : J = ∑ p : Bp S, Jb p := by
    refine split_eq Finset.univ Bk ?_ J ?_
    · intro i _ j _ hij
      refine Set.disjoint_left.mpr fun x hi hj => hij (Subtype.ext ?_)
      exact (bc_of_mem_blk S.toDomSeq i.2 hi).symm.trans (bc_of_mem_blk S.toDomSeq j.2 hj)
    · intro i x hx
      exact (hx ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ (Finset.mem_univ _) (mem_blk_bc S x)).elim
  have hTerm (p : Bp S) : n2 (restr (Bk y) (G₀ (Jb p))) ≤
      (K * B * E) * Real.exp (-(τ * S.dF y.1 p.1)) := by
    have hp := aB_pos S p
    let W := Real.exp (-(σ * S.dF y.1 p.1))
    let Ep := Real.exp (-(τ * S.dF p.1 p₀.1))
    have key := vector_dirichlet_first_approx_value_l2 hM hR hme heM hD hG U hM3
      hσ hσρ hC hKernel y p (Jb p) (restr_supp _ _)
    have hE : W * Ep ≤ E * Real.exp (-(τ * S.dF y.1 p.1)) := by
      dsimp only [W, Ep, E]
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (S.dF_triangle y.1 p.1 p₀.1) hτ,
        mul_le_mul_of_nonneg_right hτσ (S.dF_nonneg y.1 p.1)]
    calc
      _ ≤ K * (s * aB S p) * W * n2 (Jb p) := key.trans_eq (by
        change 48 * ((s * aB S y) * (s * aB S p) * (C * Real.exp (4 * ρ)) * W * n2 (Jb p)) = _
        dsimp only [K]
        ring)
      _ ≤ K * (s * aB S p) * W * ((s * aB S p)⁻¹ * B * Ep) :=
        mul_le_mul_of_nonneg_left (hJ p) (by dsimp only [W]; positivity)
      _ = K * B * (W * Ep) := by
        have he : s * aB S p * (s * aB S p)⁻¹ = 1 :=
          mul_inv_cancel₀ (mul_pos hs hp).ne'
        calc
          _ = (s * aB S p * (s * aB S p)⁻¹) * (K * B * (W * Ep)) := by ring
          _ = _ := by rw [he, one_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hE (mul_nonneg hK hB)).trans_eq (by ring)
  have hSplit : restr (Bk y) (G₀ J) = ∑ p : Bp S, restr (Bk y) (G₀ (Jb p)) := by
    rw [hpart, map_sum]
    funext i x
    simp only [restr, Finset.sum_apply]
    split_ifs <;> simp
  change n2 (restr (Bk y) (G₀ J)) ≤ K * c * B * E
  rw [hSplit]
  refine (Finset.le_sum_of_subadditive (fun v : Forms => n2 v) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum fun p _ => hTerm p).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum (by dsimp only [E]; positivity)).trans_eq (by ring)

set_option maxHeartbeats 3500000 in
/-- The full vector inverse has one physical spacing at each block. -/
theorem vector_dirichlet_green_value_l2_of_remainder
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hUnit : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)))
    {ρ τ C b δ c : ℝ}
    (hτ : 0 ≤ τ) (hρ : 2 * τ ≤ ρ) (hC : 0 ≤ C) (hb : 0 ≤ b) (hc : 0 ≤ c) (hSmall : b * S.L * c < 1)
    (hRate : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) + 2 * τ ≤ δ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C)
    (y p : Bp S) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let A := Asop S hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    let s := SequenceAverages.a0 S
    let K := (s * aB S y) * (48 * C * Real.exp (4 * ρ))
    ‖LinearMap.toContinuousLinearMap R‖ < 1 →
    (∀ z p' : Bp S, ∀ f : Forms, SuppIn (↑(block(p'.1)) : Set Fine) f →
      n2 (restr (↑(block(z.1)) : Set Fine) (R f)) ≤ b * Real.exp (-(δ * S.dF z.1 p'.1)) * n2 f) →
    n2 (restr (↑(block(y.1)) : Set Fine) (cinv P Δ J)) ≤
      K * c / (1 - b * S.L * c) * (s * aB S p) * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
  classical
  dsimp only
  intro hNorm hRow
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let A := Asop S hG U
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
  let Z : Forms →L[ℂ] Forms := ∑' n : ℕ, (LinearMap.toContinuousLinearMap R) ^ n
  let s := SequenceAverages.a0 S
  let K := (s * aB S y) * (48 * C * Real.exp (4 * ρ))
  let M := (s * aB S p) * n2 J
  let Bk (z : Bp S) : Set Fine := ↑(block(z.1))
  have ha : 0 < s * aB S p := mul_pos (SequenceAverages.a0_pos S) (aB_pos S p)
  have hM₀ : 0 ≤ M := mul_nonneg ha.le (n2_nonneg J)
  have hScale : 0 ≤ M / (1 - b * S.L * c) := div_nonneg hM₀ (sub_nonneg.mpr hSmall.le)
  have hSrc (z : Bp S) : n2 (restr (Bk z) J) ≤
      (s * aB S z)⁻¹ * M * Real.exp (-(τ * S.dF z.1 p.1)) := by
    by_cases hz : z = p
    · subst z
      rw [S.dF_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
      have he : (s * aB S p)⁻¹ * M = n2 J := by
        dsimp only [M]
        rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      rw [he]
      exact n2_restr_le _ _
    · have hZero : restr (Bk z) J = 0 := by
        funext i x
        by_cases hx : x ∈ Bk z
        · rw [show restr (Bk z) J i x = J i x by simp [restr, hx]]
          apply hJ i x
          intro ht
          exact hz (Subtype.ext ((bc_of_mem_blk S.toDomSeq z.2 hx).symm.trans (bc_of_mem_blk S.toDomSeq p.2 ht)))
        · simp [restr, hx]
      rw [hZero, n2_zero]
      have h := mul_pos (SequenceAverages.a0_pos S) (aB_pos S z)
      positivity
  have hZ := vector_remainder_neumann_l2_inverse_spacing_profile R hb hτ hc hM₀
    hSmall hNorm hRate hRow p hsum J hSrc
  have hInv := (vector_series_cubes hM hR hme heM hD hG U (by omega) hRM hn
    (fun q hq => (hKernel q hq).1) hUnit hNorm).2
  have key := vector_dirichlet_first_approx_value_l2_profile hM hR hme heM hD hG U hM3
    hτ (le_refl (2 * τ)) hρ hC hScale (fun q hq => (hKernel q hq).2)
    y p (hsum y) (Z J) hZ
  rw [hInv]
  refine key.trans_eq ?_
  change K * c * (M / (1 - b * S.L * c)) * _ = _
  dsimp only [M]
  ring

end WalkLocal
end CoreLean

