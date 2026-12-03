import CoreLean.WalkVectorDirichletProjectionL2

/-! Exponential block bounds for the adjoint pair formed by the local
projection cutoff commutator and its negative. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds PartitionUnity SmallFieldBlocks
  WalkBridge VecUnits SequenceOperators BlockCalc SequenceSymmetry ConcretePairing PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

/-- The local projection with physical derivatives commuted past the cutoff. -/
noncomputable def projectionCutoffComm (Q : Op) (h : Fine → ℝ) : Op := Q * HL h - HL h * Q

set_option maxHeartbeats 2300000 in
-- Subtract the cutoff at the observation site before applying the block kernel.
/-- The cutoff variation transfers a block bound for the projection to
its commutator. The variation spends a specified part of the decay rate. -/
theorem projection_cutoff_comm_BB (Q : Op) (h : Fine → ℝ)
    {b K ρ γ : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hQ : BB (aB S) (dB S) Q (nrmB1 S) (nrmB1 S) Finset.univ Finset.univ b (-2) ρ)
    (hVar : ∀ x z, |h z - h x| ≤ K * Real.exp (γ * S.dF x z)) :
    BB (aB S) (dB S) (projectionCutoffComm Q h) (nrmB1 S) (nrmB1 S)
      Finset.univ Finset.univ (4 * b * K * Real.exp (4 * γ)) (-2) (ρ - γ) := by
  intro f y
  refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
  let k := K * Real.exp (4 * γ)
  let B := b * (aB S y) ^ (-2 : ℤ) *
    ∑ z : Bp S, Real.exp (-((ρ - γ) * dB S y z)) * nrmB1 S f z
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hcoef : 0 ≤ b * (aB S y) ^ (-2 : ℤ) := mul_nonneg hb (zpow_pos (aB_pos S y) _).le
  have hB : 0 ≤ B := mul_nonneg hcoef (Finset.sum_nonneg fun z _ =>
    mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ => nrmB_nonneg _ _))
  have hp (x : Fine) (hx : x ∈ block(y.1)) (i : Fin 4) :
      ‖projectionCutoffComm Q h f i x‖ ≤ k * B := by
    let w := HL (fun z => h z - h x) f
    have hw : w = HL h f - (h x : ℂ) • f := by
      funext i z
      simp [w, HL_apply, hmul, Complex.ofReal_sub, sub_smul]
    have he : projectionCutoffComm Q h f i x = Q w i x := by
      rw [hw, map_sub, map_smul]
      rfl
    have hW (p : Bp S) : nrmB1 S w p ≤ (k * Real.exp (γ * dB S y p)) * nrmB1 S f p := by
      unfold nrmB1
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hnn := nrmB_nonneg (f j) p
      refine nrmB_le_of (by positivity) fun z hz => ?_
      have hx₂ := dF_bc_le S x
      rw [bc_of_mem_blk S.toDomSeq y.2 hx] at hx₂
      have hz₂ := dF_bc_le S z
      rw [bc_of_mem_blk S.toDomSeq p.2 hz, S.dF_comm z p.1] at hz₂
      have hdist : S.dF x z ≤ dB S y p + 4 := by
        change S.dF x z ≤ S.dF y.1 p.1 + 4
        linarith only [S.dF_triangle x y.1 z, S.dF_triangle y.1 p.1 z, hx₂, hz₂]
      have hex : Real.exp (γ * S.dF x z) ≤ Real.exp (4 * γ) * Real.exp (γ * dB S y p) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hdist hγ])
      have hhz : |h z - h x| ≤ k * Real.exp (γ * dB S y p) :=
        (hVar x z).trans ((mul_le_mul_of_nonneg_left hex hK).trans_eq (by dsimp only [k]; ring))
      change ‖((h z - h x : ℝ) : ℂ) • f j z‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hhz (norm_le_nrmB _ p hz) (norm_nonneg _) (by positivity)
    have hsum : (∑ p : Bp S, Real.exp (-(ρ * dB S y p)) * nrmB1 S w p) ≤
        k * ∑ p : Bp S, Real.exp (-((ρ - γ) * dB S y p)) * nrmB1 S f p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      refine (mul_le_mul_of_nonneg_left (hW p) (Real.exp_nonneg _)).trans_eq ?_
      rw [show Real.exp (-((ρ - γ) * dB S y p)) =
          Real.exp (-(ρ * dB S y p)) * Real.exp (γ * dB S y p) by
        rw [← Real.exp_add]; congr 1; ring]
      ring
    have hv : ‖Q w i x‖ ≤ nrmB1 S (Q w) y :=
      (norm_le_nrmB _ y hx).trans
        (Finset.single_le_sum (fun j _ => nrmB_nonneg (Q w j) y) (Finset.mem_univ i))
    rw [he]
    refine (hv.trans ((hQ w y).2 (Finset.mem_univ y))).trans ?_
    exact (mul_le_mul_of_nonneg_left hsum hcoef).trans_eq (by dsimp only [B]; ring)
  unfold nrmB1
  calc
    _ ≤ ∑ _i : Fin 4, k * B := Finset.sum_le_sum fun i _ => nrmB_le_of (mul_nonneg hk hB) fun x hx => hp x hx i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      dsimp only [k, B, nrmB1]
      ring

private theorem projection_cutoff_comm_pair (Q : Op) (h : Fine → ℝ)
    (hQ : ∀ f g : Forms, pairForm1 (aC S) (Q f) g = pairForm1 (aC S) f (Q g))
    (f g : Forms) :
    ∑ x, ∑ i, ntr (projectionCutoffComm Q h f i x * g i x) =
      ∑ x, ∑ i, ntr (f i x * (-projectionCutoffComm Q h) g i x) := by
  have h : pairForm1 (aC S) (projectionCutoffComm Q h f) g =
      pairForm1 (aC S) f ((-projectionCutoffComm Q h) g) := by
    change pairForm1 (aC S) (Q (HL h f) - HL h (Q f)) g =
      pairForm1 (aC S) f (-(Q (HL h g) - HL h (Q g)))
    rw [neg_sub, map_sub, LinearMap.sub_apply, map_sub, hQ, HL_pairForm1_symm, HL_pairForm1_symm, hQ]
  have he (u v : Forms) :
      pairForm1 (aC S) u v = (aC S) ^ 4 * ∑ x, ∑ i, ntr (u i x * v i x) := by
    simp only [pairForm1_apply', wpair_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he, he] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (aC_ne S)) h

private theorem projection_cutoff_comm_neg_BB (Q : Op) (h : Fine → ℝ) {b δ : ℝ}
    (hC : BB (aB S) (dB S) (projectionCutoffComm Q h) (nrmB1 S) (nrmB1 S)
      Finset.univ Finset.univ b (-2) δ) :
    BB (aB S) (dB S) (-projectionCutoffComm Q h) (nrmB1 S) (nrmB1 S)
      Finset.univ Finset.univ b (-2) δ := by
  intro v z
  have hz : nrmB1 S ((-projectionCutoffComm Q h) v) z = nrmB1 S (projectionCutoffComm Q h v) z := by
    unfold nrmB1 nrmB
    simp only [LinearMap.neg_apply, Pi.neg_apply, nnNorm_neg]
  simpa only [hz] using hC v z

set_option maxHeartbeats 1000000 in
/-- The local projection commutator's block Hilbert–Schmidt bound,
using both directions of the cutoff variation through antisymmetry. -/
theorem projection_cutoff_comm_block_l2 (Q : Op) (h : Fine → ℝ)
    (hSym : ∀ f g : Forms, pairForm1 (aC S) (Q f) g = pairForm1 (aC S) f (Q g))
    {b K ρ γ : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hQ : BB (aB S) (dB S) Q (nrmB1 S) (nrmB1 S) Finset.univ Finset.univ b (-2) ρ)
    (hVar : ∀ x z, |h z - h x| ≤ K * Real.exp (γ * S.dF x z))
    (y p : Bp S) (f : Forms) (hf : SuppIn (↑(block(p.1)) : Set Fine) f) :
    n2 (restr (↑(block(y.1)) : Set Fine) (projectionCutoffComm Q h f)) ≤
      (Real.sqrt ((N : ℝ) ^ 3) * (16 * b * K * Real.exp (4 * γ)) * (aB S y)⁻¹ * (aB S p)⁻¹ *
        Real.exp (-((ρ - γ) * dB S y p))) * n2 f := by
  let C := projectionCutoffComm Q h
  have hC := projection_cutoff_comm_BB Q h hb hK hγ hQ hVar
  have h := vector_BB_pair_block_l2 C (-C) (projection_cutoff_comm_pair Q h hSym)
    Finset.univ Finset.univ (by positivity) hC (projection_cutoff_comm_neg_BB Q h hC)
    y p (Finset.mem_univ y) (Finset.mem_univ p) f hf
  refine h.trans_eq ?_
  ring

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 2500000 in
-- If the cutoff differs at two sites, one of them can serve as the near endpoint.
/-- The physical local projection commutator on the clipped walk
sequence, with the actual partition cutoff. A one-spacing value
profile gives the inverse walk size and inverse output spacing. -/
theorem vector_dirichlet_local_projection_comm_l2
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {C b ρ γ σ A c : ℝ} (hC : 0 ≤ C) (hLip : ∀ x z, |prof x - prof z| ≤ C * |x - z|)
    (hb : 0 ≤ b) (hγ₀ : 0 ≤ γ) (hγ : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < γ)
    (hσ : 0 ≤ σ) (hRate : 2 * σ ≤ ρ - γ) (hA : 0 ≤ A) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let d : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Dl⟩
    let Q := vectorDirichletDP hG T U Dl
    let h := hWDir S hM hR hD q
    let s := SequenceAverages.a0 S
    let M := (S.L : ℝ) ^ S.mM
    let k := (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 *
      (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
    UnitG' T hG d → UnitMD T hG d →
    BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ (b / s ^ 2) (-2) ρ →
    ∀ y p₀ : Bp T, (∑ p : Bp T, Real.exp (-(σ * T.dF y.1 p.1)) ≤ c) →
    ∀ v : Form1 N (SequenceAverages.N0 T),
      (∀ p : Bp T, n2 (restr (↑(Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1) :
        Set (Site (SequenceAverages.N0 T))) v) ≤ (s * aB T p) * A * Real.exp (-(σ * T.dF p.1 p₀.1))) →
      n2 (restr (↑(Blk T.toDomSeq (T.toDomSeq.sc y.1) y.1) :
        Set (Site (SequenceAverages.N0 T))) (projectionCutoffComm Q h v)) ≤
        (Real.sqrt ((N : ℝ) ^ 3) * (16 * b * k * Real.exp (4 * γ)) * A * c) /
          (M * (s * aB T y)) * Real.exp (-(σ * T.dF y.1 p₀.1)) := by
  dsimp only
  intro hGT hMT hQ y p₀ hsum v hV
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let Dl : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let UT : Config N (SequenceAverages.N0 T) := U
  let Q := vectorDirichletDP hG T UT Dl
  let h : Site (SequenceAverages.N0 T) → ℝ := hWDir S hM hR hD q
  let s := SequenceAverages.a0 S
  let M := (S.L : ℝ) ^ S.mM
  let k := (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 *
    (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
  let K := k / M
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM₀ : 0 < M := pow_pos hL _
  have hK : 0 ≤ K := by
    have h := sub_pos.mpr hγ
    dsimp only [K, k]
    positivity
  have hVar₀ (x z : Site (SequenceAverages.N0 T)) (hx : h x ≠ 0) :
      |h z - h x| ≤ K * Real.exp (γ * T.dF x z) := by
    have hdist := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hx)
    have hpos := sM_pos (S := S) q.1
    have hnear : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1 := by
      linarith only [hdist, hpos]
    have he := dir_cutoff_weighted_variation hM hR hD hme heM hq S.one_le_R hC hLip hnear hγ z
    refine he.trans_eq ?_
    dsimp only [K, k]
    ring
  have hVar (x z : Site (SequenceAverages.N0 T)) : |h z - h x| ≤ K * Real.exp (γ * T.dF x z) := by
    by_cases hx : h x = 0
    · by_cases hz : h z = 0
      · simp only [hx, hz, sub_zero, abs_zero]
        exact mul_nonneg hK (Real.exp_nonneg _)
      · rw [abs_sub_comm, T.dF_comm]
        exact hVar₀ z x hz
    · exact hVar₀ x z hx
  have hS := vectorDirichletDP_pairForm1_symm hG T UT Dl hGT hMT
  let Cq := projectionCutoffComm Q h
  have hb' : 0 ≤ b / s ^ 2 := div_nonneg hb (sq_nonneg _)
  have hBB := projection_cutoff_comm_BB Q h hb' hK hγ₀ hQ hVar
  have hBBt := projection_cutoff_comm_neg_BB Q h hBB
  have hv (p : Bp T) :
      n2 (restr (↑(Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1) :
        Set (Site (SequenceAverages.N0 T))) v) ≤ aB T p * (s * A) * Real.exp (-(σ * T.dF p.1 p₀.1)) :=
    (hV p).trans_eq (by ring)
  have key := vector_BB_pair_profile_l2 Cq (-Cq) (projection_cutoff_comm_pair Q h hS)
    (by positivity : 0 ≤ 4 * (b / s ^ 2) * K * Real.exp (4 * γ)) hσ hRate (mul_nonneg hs.le hA)
    hBB hBBt y p₀ hsum v hv
  refine key.trans_eq ?_
  have ha := (aB_pos T y).ne'
  change √((N : ℝ) ^ 3) * (4 * (4 * (b / s ^ 2) * K * Real.exp (4 * γ))) *
    (aB T y)⁻¹ * (s * A) * c * Real.exp (-(σ * T.dF y.1 p₀.1)) =
      (√((N : ℝ) ^ 3) * (16 * b * k * Real.exp (4 * γ)) * A * c) /
        (M * (s * aB T y)) * Real.exp (-(σ * T.dF y.1 p₀.1))
  dsimp only [K]
  field_simp [hs.ne', hM₀.ne', ha]
  <;> ring

set_option maxHeartbeats 3300000 in
-- The original block is partitioned by local blocks and the spacing ratios spend part of the decay.
/-- Transfer a local Hilbert–Schmidt profile of any integer spacing
order to the
original determining blocks. The input centre is shared by the two
sequences. This includes original output blocks outside the region
where the two block decompositions coincide. -/
theorem vector_cube_spacing_profile_original
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (p y : Bp S) (v : Forms) (k : ℤ) {A σ τ c : ℝ} (hA : 0 ≤ A) (hτ : 0 ≤ τ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
    (k.natAbs : ℝ) * (εS + εT) + 2 * τ ≤ σ →
    ∀ p₀ : Bp T, p₀.1 = p.1 → aB T p₀ = aB S p →
      (∑ z : Bp T, Real.exp (-(τ * T.dF p₀.1 z.1)) ≤ c) →
      (∀ z : Bp T, n2 (restr (↑(Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1) :
        Set (Site (SequenceAverages.N0 T))) v) ≤
        A * aB T z ^ k * Real.exp (-(σ * T.dF z.1 p₀.1))) →
      n2 (restr (↑(block(y.1)) : Set Fine) v) ≤
        A * ((S.L : ℝ) ^ k.natAbs) ^ 2 * Real.exp (4 * (τ + k.natAbs * εS)) * c * aB S y ^ k *
          Real.exp (-(τ * S.dF y.1 p.1)) := by
  classical
  dsimp only
  intro hRate p₀ hp₀ hap hsum hv
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let n := (k.natAbs : ℝ)
  let L := (S.L : ℝ) ^ k.natAbs
  let Y := block(y.1)
  let vY := restr (↑Y : Set Fine) v
  let Bk (z : Bp T) : Finset Fine := Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1
  let f (z : Bp T) := restr (↑(Bk z) : Set Fine) vY
  let E := Real.exp (-(τ * S.dF y.1 p.1))
  let C := A * L ^ 2 * Real.exp (4 * (τ + n * εS)) * aB S y ^ k * E
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLT : (1 : ℝ) ≤ T.L := hL
  have hεS : 0 ≤ εS := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hεT : 0 ≤ εT := div_nonneg (Real.log_nonneg hLT) (by positivity)
  have hk : 0 ≤ n := Nat.cast_nonneg _
  have hY : 0 ≤ aB S y ^ k := (zpow_pos (aB_pos S y) _).le
  have hC : 0 ≤ C := by
    dsimp only [C, E]
    positivity
  have hpart : vY = ∑ z : Bp T, f z := by
    refine split_eq Finset.univ (fun z => (↑(Bk z) : Set Fine)) ?_ vY ?_
    · intro i _ j _ hij
      refine Set.disjoint_left.mpr fun x hi hj => hij (Subtype.ext ?_)
      exact (bc_of_mem_blk T.toDomSeq i.2 hi).symm.trans (bc_of_mem_blk T.toDomSeq j.2 hj)
    · intro i x hx
      exact (hx ⟨bc T.toDomSeq x, bc_mem_detB T x⟩ (Finset.mem_univ _) (mem_blk_bc T x)).elim
  have hterm (z : Bp T) : n2 (f z) ≤ C * Real.exp (-(τ * T.dF p₀.1 z.1)) := by
    by_cases hn : ∃ x ∈ Y, x ∈ Bk z
    swap
    · have he : f z = 0 := by
        funext i x
        by_cases hx : x ∈ Y
        · have hz : x ∉ Bk z := fun hz => hn ⟨x, hx, hz⟩
          simp [f, restr, hz]
        · simp [f, vY, restr, hx]
      rw [he, n2_zero]
      exact mul_nonneg hC (Real.exp_nonneg _)
    obtain ⟨x, hx, hz⟩ := hn
    have hd : S.dF y.1 p.1 ≤ 4 + T.dF z.1 p₀.1 := by
      have h₁ := dF_bc_le S x
      rw [bc_of_mem_blk S.toDomSeq y.2 hx, S.dF_comm x y.1] at h₁
      have h₂ := dF_bc_le T x
      rw [bc_of_mem_blk T.toDomSeq z.2 hz] at h₂
      have h₃ := (dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) x z.1).trans h₂
      have h₄ : S.dF z.1 p.1 ≤ T.dF z.1 p₀.1 := by
        rw [hp₀]
        exact dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) z.1 p.1
      have h₅ := S.dF_triangle y.1 x z.1
      have h₆ := S.dF_triangle y.1 z.1 p.1
      linarith only [h₁, h₃, h₄, h₅, h₆]
    have haT : aB T z ^ k ≤ L * aB S p ^ k * Real.exp (n * εT * T.dF z.1 p₀.1) := by
      have he := zpow_ratio_le (aB_pos T) (dB_nonneg T) hLT hεT (aB_up T) (aB_dn T) k p₀ z
      change aB T z ^ k ≤ L * aB T p₀ ^ k * Real.exp (n * εT * T.dF p₀.1 z.1) at he
      rwa [hap, T.dF_comm] at he
    have haS : aB S p ^ k ≤ L * aB S y ^ k * Real.exp (n * εS * S.dF y.1 p.1) :=
      zpow_ratio_le (aB_pos S) (dB_nonneg S) hL hεS (aB_up S) (aB_dn S) k y p
    have hs : aB T z ^ k ≤ L ^ 2 * aB S y ^ k *
        Real.exp (n * εT * T.dF z.1 p₀.1) * Real.exp (n * εS * S.dF y.1 p.1) := by
      refine haT.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haS (by positivity))
        (Real.exp_nonneg _)).trans_eq ?_)
      ring
    have hE : Real.exp (n * εT * T.dF z.1 p₀.1) * Real.exp (n * εS * S.dF y.1 p.1) *
        Real.exp (-(σ * T.dF z.1 p₀.1)) ≤
          Real.exp (4 * (τ + n * εS)) * E * Real.exp (-(τ * T.dF p₀.1 z.1)) := by
      dsimp only [E]
      rw [T.dF_comm p₀.1 z.1, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hr : n * (εS + εT) + 2 * τ ≤ σ := hRate
      linarith only [mul_le_mul_of_nonneg_left hd (add_nonneg hτ (mul_nonneg hk hεS)),
        mul_le_mul_of_nonneg_right hr (T.dF_nonneg z.1 p₀.1)]
    have hcap : f z = restr (↑(Bk z ∩ Y) : Set Fine) v := by
      funext i a
      by_cases ha : a ∈ Bk z <;> by_cases hb : a ∈ Y <;> simp [f, restr, vY, ha, hb]
    calc
      _ ≤ n2 (restr (↑(Bk z) : Set Fine) v) := by
        rw [hcap]
        exact n2_restr_mono Finset.inter_subset_left v
      _ ≤ A * aB T z ^ k * Real.exp (-(σ * T.dF z.1 p₀.1)) := hv z
      _ ≤ A * (L ^ 2 * aB S y ^ k *
        Real.exp (n * εT * T.dF z.1 p₀.1) * Real.exp (n * εS * S.dF y.1 p.1)) *
        Real.exp (-(σ * T.dF z.1 p₀.1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hA) (Real.exp_nonneg _)
      _ ≤ _ := by
        dsimp only [C]
        nlinarith only [mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ A * L ^ 2 * aB S y ^ k)]
  change n2 vY ≤ _
  rw [hpart]
  refine (Finset.le_sum_of_subadditive (fun f : Forms => n2 f) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum hC).trans_eq ?_
  change C * c = A * L ^ 2 * Real.exp (4 * (τ + n * εS)) * c * aB S y ^ k * E
  dsimp only [C, E]
  ring

/-- Transfer the inverse-spacing profile of a clipped operator to the
original determining blocks. -/
theorem vector_cube_inverse_spacing_profile_original
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (p y : Bp S) (v : Forms) {A σ τ c : ℝ} (hA : 0 ≤ A) (hτ : 0 ≤ τ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
    εS + εT + 2 * τ ≤ σ →
    ∀ p₀ : Bp T, p₀.1 = p.1 → aB T p₀ = aB S p →
      (∑ z : Bp T, Real.exp (-(τ * T.dF p₀.1 z.1)) ≤ c) →
      (∀ z : Bp T, n2 (restr (↑(Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1) :
        Set (Site (SequenceAverages.N0 T))) v) ≤
        A * (aB T z)⁻¹ * Real.exp (-(σ * T.dF z.1 p₀.1))) →
      n2 (restr (↑(block(y.1)) : Set Fine) v) ≤
        A * (S.L : ℝ) ^ 2 * Real.exp (4 * (τ + εS)) * c * (aB S y)⁻¹ *
          Real.exp (-(τ * S.dF y.1 p.1)) := by
  dsimp only
  intro hRate p₀ hp₀ hap hsum hv
  have key := vector_cube_spacing_profile_original hM hR hme heM hD q hq p y v (-1)
    hA hτ (by simpa using hRate) p₀ hp₀ hap hsum (fun z => by simpa only [zpow_neg_one] using hv z)
  simpa using key

set_option maxHeartbeats 2700000 in
-- The source determining block lies in the region of block coincidence.
/-- The cutoff–projection commutator on every original output block,
with the local Green field's order-one value profile as input. -/
theorem vector_dirichlet_projection_commutator_original_l2
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (p y : Bp S) (hp : p ∈ ptsB hM hR q) (v : Forms)
    {C b ρ γ σ τ A c c' : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x z, |prof x - prof z| ≤ C * |x - z|)
    (hb : 0 ≤ b) (hγ₀ : 0 ≤ γ) (hγ : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < γ)
    (hσ : 0 ≤ σ) (hRate : 2 * σ ≤ ρ - γ) (hτ : 0 ≤ τ) (hA : 0 ≤ A) (hc : 0 ≤ c) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let d : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Dl⟩
    let Q : Op := vectorDirichletDP hG T U Dl
    let h := hWDir S hM hR hD q
    let s := SequenceAverages.a0 S
    let M := (S.L : ℝ) ^ S.mM
    let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
    let k := (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 * (Real.exp γ / (γ - εS))
    let B := (Real.sqrt ((N : ℝ) ^ 3) * (16 * b * k * Real.exp (4 * γ)) * A * c) / (M * s)
    UnitG' T hG d → UnitMD T hG d →
    BB (aB T) (dB T) (show Module.End ℂ (Form1 N (SequenceAverages.N0 T)) from Q)
      (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ (b / s ^ 2) (-2) ρ →
    εS + εT + 2 * τ ≤ σ →
    (∀ z : Bp T, ∑ i : Bp T, Real.exp (-(σ * T.dF z.1 i.1)) ≤ c) →
    (∑ z : Bp T, Real.exp (-(τ * T.dF p.1 z.1)) ≤ c') →
    (∀ z : Bp T, n2 (restr (↑(Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1) :
      Set (Site (SequenceAverages.N0 T))) v) ≤
      (s * aB T z) * A * Real.exp (-(σ * T.dF z.1 p.1))) →
    n2 (restr (↑(block(y.1)) : Set Fine) (projectionCutoffComm Q h v)) ≤
      B * (S.L : ℝ) ^ 2 * Real.exp (4 * (τ + εS)) * c' * (aB S y)⁻¹ *
        Real.exp (-(τ * S.dF y.1 p.1)) := by
  dsimp only
  intro hGT hMT hQ hDecay hsum hsum' hv
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let Q : Op := vectorDirichletDP hG T U Dl
  let h := hWDir S hM hR hD q
  let s := SequenceAverages.a0 S
  let M := (S.L : ℝ) ^ S.mM
  let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let k := (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 * (Real.exp γ / (γ - εS))
  let B := (Real.sqrt ((N : ℝ) ^ 3) * (16 * b * k * Real.exp (4 * γ)) * A * c) / (M * s)
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hM₀ : 0 < M := pow_pos (by exact_mod_cast S.Lpos) _
  have hk : 0 ≤ k := by
    have h := sub_pos.mpr hγ
    dsimp only [k]
    positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hNear : dist (S.ef p.1) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have h := near_of_ptsQ hM hR hqt hM3 ((mem_ptsB hM hR).mp hp) (bc_of_detB S p.2)
    linarith only [h, sM_pos (S := S) q.1]
  let p₀ : Bp T := ⟨p.1, (detB_near_iff hM hR hqt hme heM hNear).mpr p.2⟩
  have hap : aB T p₀ = aB S p := by
    change (S.L : ℝ) ^ T.toDomSeq.sc p.1 = (S.L : ℝ) ^ S.toDomSeq.sc p.1
    rw [sc_near_eq hM hR hqt hme heM hNear]
  refine vector_cube_inverse_spacing_profile_original hM hR hme heM hD q hq p y
    (projectionCutoffComm Q h v) hB hτ hDecay p₀ rfl hap hsum' ?_
  intro z
  have key := vector_dirichlet_local_projection_comm_l2 hG hM hR hme heM hD U q hq
    hC hLip hb hγ₀ hγ hσ hRate hA hGT hMT hQ z p₀ (hsum z) v hv
  refine key.trans_eq ?_
  change (√((N : ℝ) ^ 3) * (16 * b * k * Real.exp (4 * γ)) * A * c) /
      (M * (s * aB T z)) * Real.exp (-(σ * T.dF z.1 p₀.1)) =
    B * (aB T z)⁻¹ * Real.exp (-(σ * T.dF z.1 p₀.1))
  dsimp only [B]
  field_simp [hs.ne', hM₀.ne', (aB_pos T z).ne']
  <;> ring

end WalkLocal
end CoreLean
