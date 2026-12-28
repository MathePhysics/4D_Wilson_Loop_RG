module

public import CoreLean.FF2
public import CoreLean.GWB2b
public import CoreLean.LocalUnitsSource

@[expose] public section

/-! # `lem:g-walks`: values and gradients of `h_□G_□h_□J` on the given blocks

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the first factor `𝓕_□ = h_□G_□h_□` on a source
`J` supported in one block `Δ(z)` with `‖J‖_∞ ≤ A`, at a configuration where the clipped vector kernel of the local
sequence of `□` holds (`ClippedVectorKernel`, rate `κ = ⅞δ_sf`). Where `h_□` vanishes on `Δ(z)` the source `h_□J`
vanishes; otherwise `z` lies within `¾Ma_j` of the centre, its local block is the given one, and the local kernel bounds
hold at every site (`vec_site_of`, `vec_site_grad`). At a site `x` of `Δ(y)` the value `h_□(x)v(x)` vanishes unless
`h_□(x) ≠ 0`, and the forward difference `D(h_□v) = h_□^+Dv + (∂h_□)v` (`Dd_hmul`) vanishes unless `h_□` is nonzero at
`x` or `x + e_μ`; in both cases `x` lies within `3Ma_j` of the centre (`near_of_h_ne`), where the local scale is the given
one (`sc_near_eq`) and the local distance dominates the given one (`dF_cube_ge`). The difference of `h_□` is
`≤ K_h L^{-j_□(x + e_μ)}` (`hmC_cubeT`), and `L^{j_□(x)} ≤ L e^{ε}L^{j_□(x + e_μ)}` (`pow_sc_le_dF`, `ε ≤ 1`).
* `vec_site_grad`, `ff_val`, `ff_grad`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The gradient bounds at the sites, all components**, from those of the local kernel on the local blocks. -/
lemma vec_site_grad (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (v : Fin 4 → Site (SequenceAverages.N0 T) → Mat) {B κ F : ℝ} (y' : Site (SequenceAverages.N0 T))
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hF : 0 ≤ F)
    (hgrad : ∀ y z, y ∈ detB T.toDomSeq → z ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y → ∀ ν : Fin 4,
      √(nsq fun k => Dfw (((SequenceAverages.a0 T : ℝ) : ℂ)) U ν (v k) z) ≤
        B * Real.exp (-(κ * T.dF y y')) * ((T.L : ℝ) ^ (T.toDomSeq).sc y * F + 0))
    (μ i : Fin 4) (z : Site (SequenceAverages.N0 T)) :
    ‖Dfw 1 U μ (v i) z‖ ≤
      SequenceAverages.a0 T * Real.sqrt N * B * Real.exp (2 * κ) * F * (T.L : ℝ) ^ (T.toDomSeq).sc z *
        Real.exp (-(κ * T.dF z y')) := by
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := SequenceAverages.a0_pos T
  have hdec : Real.exp (-(κ * T.dF (bc T.toDomSeq z) y')) ≤ Real.exp (2 * κ) * Real.exp (-(κ * T.dF z y')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := T.dF_triangle z (bc T.toDomSeq z) y'
    have h2 := dF_bc_le T z
    nlinarith
  have h := hgrad _ z (bc_mem_detB T z) (mem_blk_bc T z) μ
  rw [sc_bc] at h
  have ha : (((SequenceAverages.a0 T : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  rw [Dfw_one_eq ha, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  calc SequenceAverages.a0 T * ‖Dfw (((SequenceAverages.a0 T : ℝ) : ℂ)) U μ (v i) z‖
      ≤ SequenceAverages.a0 T * (Real.sqrt N * hs (Dfw (((SequenceAverages.a0 T : ℝ) : ℂ)) U μ (v i) z)) := by
        gcongr; exact CoreLean.opNorm_le_sqrt_mul_hs _
    _ ≤ SequenceAverages.a0 T * (Real.sqrt N *
          √(nsq fun k => Dfw (((SequenceAverages.a0 T : ℝ) : ℂ)) U μ (v k) z)) := by
        gcongr; exact hs_le_sqrt_nsq (fun k => Dfw (((SequenceAverages.a0 T : ℝ) : ℂ)) U μ (v k) z) i
    _ ≤ SequenceAverages.a0 T * (Real.sqrt N * (B * Real.exp (-(κ * T.dF (bc T.toDomSeq z) y')) *
          ((T.L : ℝ) ^ (T.toDomSeq).sc z * F + 0))) := by gcongr
    _ ≤ SequenceAverages.a0 T * (Real.sqrt N * (B * (Real.exp (2 * κ) * Real.exp (-(κ * T.dF z y'))) *
          ((T.L : ℝ) ^ (T.toDomSeq).sc z * F + 0))) := by gcongr
    _ = _ := by ring

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]

/-- The source `h_□J` of a source in one block: zero if the block is centred farther than `¾Ma_j` from the centre. -/
lemma HL_src_far (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (J : Form1 N (SequenceAverages.N0 S)) (z : Bp S)
    (hJz : ∀ i x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → J i x = 0)
    (hz : 3 / 4 * sM S q.1 < dist (S.ef z.1) (cubeC hM hR (q := q))) :
    HL (hWDir S hM hR hD q) J = 0 := by
  funext μ w
  by_cases hw : w ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1
  · have hbc := bc_of_mem_blk _ z.2 hw
    have h0 := (hW_far hD hML hq w (by rw [hbc]; exact hz)).1
    show ((hWDir S hM hR hD q w : ℝ) : ℂ) • J μ w = 0
    rw [h0, Complex.ofReal_zero, zero_smul]
  · show ((hWDir S hM hR hD q w : ℝ) : ℂ) • J μ w = 0
    rw [hJz μ w hw, smul_zero]

/-- **The site bounds of `v = G_□h_□J`** for a source in the block of a point within `¾Ma_j` of the centre. -/
lemma ff_site {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S)) {Bv Bg : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg)
    (hK : ClippedVectorKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg)
    (J : Form1 N (SequenceAverages.N0 S)) (z : Bp S)
    (hJz : ∀ i x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → J i x = 0) {A : ℝ} (hA : 0 ≤ A)
    (hJA : ∀ i x, ‖J i x‖ ≤ A) (hz : dist (S.ef z.1) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let κ := 7 / 8 * dsf1 T N
    let v := vectorCubeGreen hM hR hme heM hD hG V q (HL (hWDir S hM hR hD q) J)
    (∀ i x, ‖v i x‖ ≤ Real.sqrt N * (SequenceAverages.a0 S ^ 2 * Bv) * Real.exp (2 * κ) * (2 * A) *
      (T.L : ℝ) ^ (2 * (T.toDomSeq).sc x) * Real.exp (-(κ * T.dF x z.1))) ∧
    (∀ μ i x, ‖Dfw 1 V μ (v i) x‖ ≤ SequenceAverages.a0 S * Real.sqrt N * (SequenceAverages.a0 S * Bg) *
      Real.exp (2 * κ) * (2 * A) * (T.L : ℝ) ^ (T.toDomSeq).sc x * Real.exp (-(κ * T.dF x z.1))) := by
  intro T κ v
  have hκ : 0 ≤ κ := by have := dsf1_pos T N; dsimp only [κ]; positivity
  have hz3 : dist (S.ef z.1) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have := sM_pos (S := S) q.1; linarith
  have hzT : z.1 ∈ detB T.toDomSeq := (detB_near_iff hM hR (inD_of_inDdir S hM hR hD hq) hme heM hz3).2 z.2
  have hscz : T.toDomSeq.sc z.1 = S.toDomSeq.sc z.1 := sc_near_eq hM hR (inD_of_inDdir S hM hR hD hq) hme heM hz3
  set J' := HL (hWDir S hM hR hD q) J with hJ'd
  have hJ's : ∀ k (x : Site (SequenceAverages.N0 T)),
      (T.L : ℝ) ^ (T.toDomSeq).sc z.1 ≤ (Blocks.dinf x z.1 : ℝ) → J' k x = 0 := by
    intro k x hx
    have hxB : x ∉ Blk S.toDomSeq ((S.toDomSeq).sc z.1) z.1 := fun hm => by
      have h1 := SFBounds.dinf_le_half S hm
      have h2 := half_lt_pow S.L ((S.toDomSeq).sc z.1) (by have := S.Lpos; omega)
      rw [hscz] at hx
      have h1' : (Blocks.dinf x z.1 : ℝ) ≤ (Blocks.half S.L ((S.toDomSeq).sc z.1) : ℝ) := by exact_mod_cast h1
      have hLL : (T.L : ℝ) = S.L := rfl
      rw [hLL] at hx
      linarith
    show ((hWDir S hM hR hD q x : ℝ) : ℂ) • J k x = 0
    rw [hJz k x hxB, smul_zero]
  have hJ'b : ∀ x, nsq (fun k => J' k x) ≤ (2 * A) ^ 2 := by
    intro x
    unfold nsq
    have hh : |hWDir S hM hR hD q x| ≤ 1 := by
      have h' : 0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 :=
        (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
      rw [abs_of_nonneg h'.1]; exact h'.2
    have hh2 : hWDir S hM hR hD q x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hh
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    calc ∑ k, hs2 (J' k x) ≤ ∑ _k : Fin 4, A ^ 2 := Finset.sum_le_sum fun k _ => by
          have e : J' k x = ((hWDir S hM hR hD q x : ℝ) : ℂ) • J k x := rfl
          rw [e, hs2_rsmul]
          have hJ2 : hs2 (J k x) ≤ A ^ 2 := by
            rw [← hs_sq]
            exact pow_le_pow_left₀ (hs_nonneg _) ((hs_le_opNorm hN (J k x)).trans (hJA k x)) 2
          calc hWDir S hM hR hD q x ^ 2 * hs2 (J k x) ≤ 1 * A ^ 2 :=
                mul_le_mul hh2 hJ2 (hs2_nonneg _) zero_le_one
            _ = A ^ 2 := one_mul _
      _ = (2 * A) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hDs0 : ∀ K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Mat, (∀ a b x, K a b x = 0) →
      J' + DsUc V K = J' := by
    intro K hK0
    funext μ x
    simp only [Pi.add_apply, DsUc, Dbw, hK0, Ad]
    simp
  have hval : ∀ y w, y ∈ detB T.toDomSeq → w ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y →
      √(nsq fun k => v k w) ≤ (SequenceAverages.a0 S ^ 2 * Bv) * Real.exp (-(κ * T.dF y z.1)) *
        ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * (2 * A) + (T.L : ℝ) ^ (T.toDomSeq).sc y * 0) := by
    intro y w hy hw
    have h := hK.values hy hzT hw (J := J') (K := 0) (F := 2 * A) (Γ := 0) (by positivity) le_rfl hJ's
      (fun _ _ _ _ => rfl) hJ'b (fun μ x => by simp [nsq, hs2, ntr])
    have e : (vectorCubeGreen hM hR hme heM hD hG V q) (J' + DsUc V 0) = v :=
      congrArg _ (hDs0 0 (fun _ _ _ => rfl))
    rw [← e]
    exact h.trans (le_of_eq (by rw [a0_cubeT]; ring))
  have hgrad : ∀ y w, y ∈ detB T.toDomSeq → w ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y → ∀ ν : Fin 4,
      √(nsq fun k => Dfw (((SequenceAverages.a0 T : ℝ) : ℂ)) V ν (v k) w) ≤
        (SequenceAverages.a0 S * Bg) * Real.exp (-(κ * T.dF y z.1)) *
          ((T.L : ℝ) ^ (T.toDomSeq).sc y * (2 * A) + 0) := by
    intro y w hy hw ν
    have h := hK.gradient hy hzT hw (J := J') (F := 2 * A) (by positivity) hJ's hJ'b ν
    exact h.trans (le_of_eq (by rw [a0_cubeT]; ring))
  have hs := vec_site_of T V v z.1 (mul_nonneg (by positivity) hBv) (mul_nonneg (SequenceAverages.a0_pos S).le hBg) hκ
    (by positivity) hval hgrad
  refine ⟨fun i x => ?_, fun μ i x => ?_⟩
  · have h1 := hs.1 i x
    exact h1.trans (le_of_eq (by ring))
  · have h2 := vec_site_grad T V v z.1 (mul_nonneg (SequenceAverages.a0_pos S).le hBg) hκ (by positivity) hgrad μ i x
    rw [a0_cubeT] at h2
    exact h2

/-- The number of the value bound of `h_□G_□h_□`. -/
def ffv (S T : SeqDom) (N : ℕ) (Bv : ℝ) : ℝ :=
  2 * Real.sqrt N * (SequenceAverages.a0 S ^ 2 * Bv) * Real.exp (2 * (7 / 8 * dsf1 T N)) *
    Real.exp (2 * (7 / 8 * dsf1 T N))

/-- The number of the gradient bound of `h_□G_□h_□`. -/
def ffg (S T : SeqDom) (N : ℕ) (Bv Bg C1 : ℝ) : ℝ :=
  (SequenceAverages.a0 S * Real.sqrt N * (SequenceAverages.a0 S * Bg) * Real.exp (2 * (7 / 8 * dsf1 T N)) * 2 +
    (776 * max C1 3 * S.L + 3) * S.L * Real.exp 1 *
      (Real.sqrt N * (SequenceAverages.a0 S ^ 2 * Bv) * Real.exp (2 * (7 / 8 * dsf1 T N)) * 2)) *
    Real.exp (2 * (7 / 8 * dsf1 T N))

omit [NeZero N] in
lemma HL_at {n : ℕ} (h : Site n → ℝ) (w : Fin 4 → Site n → Mat) (i : Fin 4) (x : Site n) :
    HL h w i x = ((h x : ℝ) : ℂ) • w i x := rfl

omit [NeZero N] in
lemma hWDir_abs_le {q : Cube S hM hR} (x : Site (SequenceAverages.N0 S)) : |hWDir S hM hR hD q x| ≤ 1 := by
  have h' : 0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
  rw [abs_of_nonneg h'.1]; exact h'.2

/-- **The values of `h_□G_□h_□J` on the given blocks** for a source in one block. -/
theorem ff_val {G : GaugeGroup N} (hG : G.LieInput) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S)) {Bv Bg : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg)
    (hK : ClippedVectorKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg)
    (J : Form1 N (SequenceAverages.N0 S)) (z : Bp S)
    (hJz : ∀ i x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → J i x = 0) (A : ℝ) (hA : 0 ≤ A)
    (hJA : ∀ i x, ‖J i x‖ ≤ A) (y : Bp S) (x : Site (SequenceAverages.N0 S))
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    ‖fun i => HL (hWDir S hM hR hD q)
        (vectorCubeGreen hM hR hme heM hD hG V q (HL (hWDir S hM hR hD q) J)) i x‖ ≤
      ffv S (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N Bv * aB S y ^ 2 *
        Real.exp (-(7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N * S.dF y.1 z.1)) * A := by
  classical
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hT
  set κ := 7 / 8 * dsf1 T N with hκd
  have hκ : 0 ≤ κ := by have := dsf1_pos T N; rw [hκd]; positivity
  have ha0 := SequenceAverages.a0_pos S
  have hBv' : 0 ≤ SequenceAverages.a0 S ^ 2 * Bv := mul_nonneg (sq_nonneg _) hBv
  have hv0 : 0 ≤ ffv S T N Bv := by unfold ffv; positivity
  have hRHS : 0 ≤ ffv S T N Bv * aB S y ^ 2 * Real.exp (-(κ * S.dF y.1 z.1)) * A := by
    have := aB_pos S y; positivity
  refine (pi_norm_le_iff_of_nonneg hRHS).2 fun i => ?_
  by_cases hz : dist (S.ef z.1) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1
  swap
  · rw [HL_src_far hD hML hq J z hJz (lt_of_not_ge hz), map_zero, map_zero]
    simpa using hRHS
  by_cases hx0 : hWDir S hM hR hD q x = 0
  · rw [HL_at, hx0]; simpa using hRHS
  obtain ⟨hs1, -⟩ := ff_site hme heM hD hG hq V hBv hBg hK J z hJz hA hJA hz
  have hxn : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := near_of_h_ne hD hx0 (dinf_self_le_one x)
  have hbc := bc_of_mem_blk _ y.2 hx
  have hscx : T.toDomSeq.sc x = S.toDomSeq.sc y.1 := by
    rw [sc_near_eq hM hR (inD_of_inDdir S hM hR hD hq) hme heM hxn, ← SmallFieldBlocks.sc_bc S.toDomSeq x, hbc]
  have hdT : S.dF x z.1 ≤ T.dF x z.1 :=
    dF_cube_ge hM hR hme heM (inD_of_inDdir S hM hR hD hq) (r := 0) (by norm_num) _ _
  have hdb : S.dF y.1 z.1 ≤ 2 + S.dF x z.1 := by
    have h1 := S.dF_triangle y.1 x z.1
    have h2 := dF_bc_le S x
    rw [hbc, S.dF_comm] at h2
    linarith
  have hE : Real.exp (-(κ * T.dF x z.1)) ≤ Real.exp (2 * κ) * Real.exp (-(κ * S.dF y.1 z.1)) := by
    have h1 : κ * S.dF y.1 z.1 ≤ κ * (2 + T.dF x z.1) :=
      mul_le_mul_of_nonneg_left (hdb.trans (by linarith only [hdT])) hκ
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [h1])
  have haB : (T.L : ℝ) ^ (2 * T.toDomSeq.sc x) = aB S y ^ 2 := by
    rw [hscx]; unfold aB; rw [← pow_mul, mul_comm]
  have hh := hWDir_abs_le hD (q := q) x
  calc ‖HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG V q (HL (hWDir S hM hR hD q) J)) i x‖
      = |hWDir S hM hR hD q x| *
          ‖vectorCubeGreen hM hR hme heM hD hG V q (HL (hWDir S hM hR hD q) J) i x‖ := by
        rw [HL_at, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 * ‖vectorCubeGreen hM hR hme heM hD hG V q (HL (hWDir S hM hR hD q) J) i x‖ :=
        mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ ≤ Real.sqrt N * (SequenceAverages.a0 S ^ 2 * Bv) * Real.exp (2 * κ) * (2 * A) *
          (T.L : ℝ) ^ (2 * (T.toDomSeq).sc x) * Real.exp (-(κ * T.dF x z.1)) := by rw [one_mul]; exact hs1 i x
    _ ≤ Real.sqrt N * (SequenceAverages.a0 S ^ 2 * Bv) * Real.exp (2 * κ) * (2 * A) *
          aB S y ^ 2 * (Real.exp (2 * κ) * Real.exp (-(κ * S.dF y.1 z.1))) := by
        rw [haB]; gcongr
    _ = _ := by unfold ffv; ring

/-- **The forward differences of `h_□G_□h_□J` on the given blocks** for a source in one block. -/
theorem ff_grad {G : GaugeGroup N} (hG : G.LieInput) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    {C1 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    (V : Config N (SequenceAverages.N0 S)) {Bv Bg : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg)
    (hK : ClippedVectorKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg)
    (i μ : Fin 4) (J : Form1 N (SequenceAverages.N0 S)) (w z : Bp S)
    (hJz : ∀ i x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → J i x = 0) (A : ℝ) (hA : 0 ≤ A)
    (hJA : ∀ i x, ‖J i x‖ ≤ A) (x : Site (SequenceAverages.N0 S))
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc w.1) w.1) :
    ‖Dd true V μ (HL (hWDir S hM hR hD q)
        (vectorCubeGreen hM hR hme heM hD hG V q (HL (hWDir S hM hR hD q) J)) i) x‖ ≤
      ffg S (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N Bv Bg C1 * aB S w *
        Real.exp (-(7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N * S.dF w.1 z.1)) * A := by
  classical
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hT
  set κ := 7 / 8 * dsf1 T N with hκd
  set h := hWDir S hM hR hD q with hhd
  set Kh := 776 * max C1 3 * (S.L : ℝ) + 3 with hKhd
  have hκ : 0 ≤ κ := by have := dsf1_pos T N; rw [hκd]; positivity
  have ha0 := SequenceAverages.a0_pos S
  have hBv' : 0 ≤ SequenceAverages.a0 S ^ 2 * Bv := mul_nonneg (sq_nonneg _) hBv
  have hBg' : 0 ≤ SequenceAverages.a0 S * Bg := mul_nonneg (SequenceAverages.a0_pos S).le hBg
  have hKh : 0 ≤ Kh := by have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num); positivity
  have hg0 : 0 ≤ ffg S T N Bv Bg C1 := by
    have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    unfold ffg; positivity
  have hRHS : 0 ≤ ffg S T N Bv Bg C1 * aB S w * Real.exp (-(κ * S.dF w.1 z.1)) * A := by
    have := aB_pos S w; positivity
  by_cases hz : dist (S.ef z.1) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1
  swap
  · rw [HL_src_far hD hML hq J z hJz (lt_of_not_ge hz), map_zero, map_zero]
    simpa [Dd, Dfw, Ad] using hRHS
  set v := vectorCubeGreen hM hR hme heM hD hG V q (HL h J) with hvd
  have hsh : x + sh (n := SequenceAverages.N0 S) true μ = x + unit _ μ := by simp [sh]
  have hDv : Dd true V μ (HL h v i) x =
      ((h (x + unit _ μ) : ℝ) : ℂ) • Dfw 1 V μ (v i) x + ((h (x + unit _ μ) - h x : ℝ) : ℂ) • v i x := by
    have e := Dd_hmul true V μ h (v i) x
    rw [hsh, Dd_true] at e
    exact e
  rw [hDv]
  by_cases hb : h x = 0 ∧ h (x + unit _ μ) = 0
  · rw [hb.1, hb.2]; simpa using hRHS
  have hxn : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
    by_cases hx0 : h x = 0
    · have h1 : h (x + unit _ μ) ≠ 0 := fun h1 => hb ⟨hx0, h1⟩
      exact near_of_h_ne hD h1 (by rw [Blocks.dinf_comm]; exact dinf_add_unit x μ)
    · exact near_of_h_ne hD hx0 (dinf_self_le_one x)
  obtain ⟨hs1, hs2⟩ := ff_site hme heM hD hG hq V hBv hBg hK J z hJz hA hJA hz
  have hbc := bc_of_mem_blk _ w.2 hx
  have hscx : T.toDomSeq.sc x = S.toDomSeq.sc w.1 := by
    rw [sc_near_eq hM hR (inD_of_inDdir S hM hR hD hq) hme heM hxn, ← SmallFieldBlocks.sc_bc S.toDomSeq x, hbc]
  have hdT : S.dF x z.1 ≤ T.dF x z.1 :=
    dF_cube_ge hM hR hme heM (inD_of_inDdir S hM hR hD hq) (r := 0) (by norm_num) _ _
  have hdb : S.dF w.1 z.1 ≤ 2 + S.dF x z.1 := by
    have h1 := S.dF_triangle w.1 x z.1
    have h2 := dF_bc_le S x
    rw [hbc, S.dF_comm] at h2
    linarith
  have hE : Real.exp (-(κ * T.dF x z.1)) ≤ Real.exp (2 * κ) * Real.exp (-(κ * S.dF w.1 z.1)) := by
    have h1 : κ * S.dF w.1 z.1 ≤ κ * (2 + T.dF x z.1) :=
      mul_le_mul_of_nonneg_left (hdb.trans (by linarith only [hdT])) hκ
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [h1])
  set X := (T.L : ℝ) ^ (T.toDomSeq).sc x with hXd
  have hX : 0 < X := by rw [hXd]; have : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
                        positivity
  have hXw : X = aB S w := by rw [hXd, hscx]; rfl
  have hX2 : (T.L : ℝ) ^ (2 * (T.toDomSeq).sc x) = X ^ 2 := by rw [hXd, ← pow_mul, mul_comm]
  -- the difference of `h`
  have hdh : |h (x + unit _ μ) - h x| ≤ Kh * S.L * Real.exp 1 * X⁻¹ := by
    have hmC := hmC_cubeT hme heM hD hq hC10 hC1 μ (x + unit _ μ)
    rw [add_sub_cancel_right] at hmC
    set Y := (T.L : ℝ) ^ (T.toDomSeq).sc (x + unit _ μ) with hYd
    have hY : 0 < Y := by rw [hYd]; have : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
                          positivity
    have hd1 : |h (x + unit _ μ) - h x| ≤ Kh * Y⁻¹ := by
      rw [abs_sub_comm, le_mul_inv_iff₀ hY]; exact hmC
    have hε : Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) * T.dF x (x + unit _ μ) ≤ 1 := by
      have hdn := (dF_nbr_le hRMT x μ).1
      have hd0 := T.dF_nonneg x (x + unit _ μ)
      have hLpos : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
      have hlog := Real.log_le_sub_one_of_pos hLpos
      have hl0 : 0 ≤ Real.log T.L := Real.log_nonneg (by exact_mod_cast T.Lpos)
      have hRpos : (0 : ℝ) < ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by linarith
      have hε1 : Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hRpos]; linarith
      calc _ ≤ 1 * 1 := mul_le_mul hε1 hdn hd0 zero_le_one
        _ = 1 := one_mul 1
    have hYinv := (pow_sc_le_dF T x (x + unit _ μ)).2
    have hLL : (T.L : ℝ) = S.L := rfl
    calc |h (x + unit _ μ) - h x| ≤ Kh * Y⁻¹ := hd1
      _ ≤ Kh * (S.L * X⁻¹ * Real.exp 1) := by
          gcongr
          refine hYinv.trans ?_
          rw [hLL]
          gcongr
      _ = _ := by ring
  have hh1 := hWDir_abs_le hD (q := q) (x + unit _ μ)
  have hvx := hs1 i x
  have hDvx := hs2 μ i x
  rw [hX2] at hvx
  have hE0 := (Real.exp_pos (-(κ * T.dF x z.1))).le
  calc ‖((h (x + unit _ μ) : ℝ) : ℂ) • Dfw 1 V μ (v i) x + ((h (x + unit _ μ) - h x : ℝ) : ℂ) • v i x‖
      ≤ |h (x + unit _ μ)| * ‖Dfw 1 V μ (v i) x‖ + |h (x + unit _ μ) - h x| * ‖v i x‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * (SequenceAverages.a0 S * Real.sqrt N * (SequenceAverages.a0 S * Bg) * Real.exp (2 * κ) * (2 * A) *
          X * Real.exp (-(κ * T.dF x z.1))) +
        (Kh * S.L * Real.exp 1 * X⁻¹) * (Real.sqrt N * (SequenceAverages.a0 S ^ 2 * Bv) * Real.exp (2 * κ) *
          (2 * A) * X ^ 2 * Real.exp (-(κ * T.dF x z.1))) := by
        gcongr
    _ = (SequenceAverages.a0 S * Real.sqrt N * (SequenceAverages.a0 S * Bg) * Real.exp (2 * κ) * 2 +
          Kh * S.L * Real.exp 1 * (Real.sqrt N * (SequenceAverages.a0 S ^ 2 * Bv) * Real.exp (2 * κ) * 2)) *
          X * Real.exp (-(κ * T.dF x z.1)) * A := by
        field_simp
    _ ≤ (SequenceAverages.a0 S * Real.sqrt N * (SequenceAverages.a0 S * Bg) * Real.exp (2 * κ) * 2 +
          Kh * S.L * Real.exp 1 * (Real.sqrt N * (SequenceAverages.a0 S ^ 2 * Bv) * Real.exp (2 * κ) * 2)) *
          X * (Real.exp (2 * κ) * Real.exp (-(κ * S.dF w.1 z.1))) * A := by gcongr
    _ = _ := by rw [hXw]; unfold ffg; ring

end WalkFamilies
end CoreLean

end
