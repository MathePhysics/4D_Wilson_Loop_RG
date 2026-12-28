module

public import CoreLean.VW3c7
public import CoreLean.VW3d2

@[expose] public section

/-! # `lem:vertex-walks`, terms (e): the region, the site data, and the terms `ℒ^{μ,A}_□`, `ℒ^{0,A}_□`

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (e) (l. 10195–10199): `ℒ^{0,A}_□A = ½k₀` and
`ℒ^{μ,A}_□A = ½k_μ` at `(A₂, λ₂) = (h_□²A, 0)`, from fields (`1`-forms) to sources. At a site `x` of `Δ(y)`,
`y ∈ □̃⁴`, the bounds `eq:vertex-weights` (`kV_boundL`, `k0V_boundL`) hold with `P = γa_j^{-3}`, `K̄ = Ψ = γa_j^{-2}`,
`Λ_A = L²a₀a_yM` (values of `A` on the blocks near `y`), `Λ_{dA} = 2(1 + 2C_{pu}L⁴/M_w)M` (`dfw_hsq_le`, and
`D^*_μ = −Ad·D_μ` at `x − e_μ`), `Λ₀ = Λ₁ = Λ_R = 0`, and the curvature factor of `site_links_plaq`; where `h_□`
vanishes within `2L^{j(y)}` of `y` the values and differences of `h_□²A` at the sites near `x` vanish. With
`a_j^{-1} ≤ L(a₀a_y)^{-1}` and `a₀ ≤ a₀a_y` this gives `p = −1` for `ℒ^{μ,A}` and `p = −2` for `ℒ^{0,A}`.
* `hhA`, `norm_hh_le`, `hh_zero`, `val_le_field`, `in9_of_enl4`, `aB_le_of_enl4`, `region3`, `sp_pow_bounds`;
* `vx_site`: the bounds of `p`, `K`, `ψ` near `x`;
* `A_hyp`: `VWHypL` at `(h_□²A, 0)`;
* `LmuA`, `L0A`, `LmuA_bound`, `L0A_bound`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds SmallFieldBlocks
  Transports

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- `h_□²A`, component by component. -/
def hhA (q : Cube S hM hR) (A : Form1 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun ν => hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q (A ν))

lemma norm_hh_le (q : Cube S hM hR) (f : Fine → Mat) (z : Fine) :
    ‖hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f) z‖ ≤ ‖f z‖ := by
  have hh : 0 ≤ hWDir S hM hR hD q z ∧ hWDir S hM hR hD q z ≤ 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
  change ‖((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • f z)‖ ≤ ‖f z‖
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh.1]
  have h0 := norm_nonneg (f z)
  have h1 : hWDir S hM hR hD q z * ‖f z‖ ≤ ‖f z‖ := mul_le_of_le_one_left h0 hh.2
  exact (mul_le_mul_of_nonneg_left h1 hh.1).trans (mul_le_of_le_one_left h0 hh.2)

lemma hh_zero (q : Cube S hM hR) (f : Fine → Mat) {z : Fine} (h0 : hWDir S hM hR hD q z = 0) :
    hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f) z = 0 := by
  change ((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • f z) = 0
  rw [h0]
  simp

omit hD in
/-- **The value of a field on its block**: `‖u(z)‖ ≤ a₀a_{y(z)}N_{y(z)}(u)`. -/
lemma val_le_field (U : Config N (SequenceAverages.N0 S)) (β : ℝ) {k : ℕ} (u : Fin k → Fine → Mat) (z : Fine) :
    ‖fun i => u i z‖ ≤ SequenceAverages.a0 S * aB S (bcB S z) * retainedBlockNorm U β (.field k) u (bcB S z) := by
  have h := blk_field_le U β u (bcB S z) (mem_blockOf_bcB z)
  have hv : 0 < SequenceAverages.a0 S * aB S (bcB S z) := mul_pos (SequenceAverages.a0_pos S) (aB_pos S _)
  have h2 : (SequenceAverages.a0 S * aB S (bcB S z))⁻¹ * ‖fun i => u i z‖ ≤
      retainedBlockNorm U β (.field k) u (bcB S z) := le_trans (le_add_of_nonneg_right (norm_nonneg _)) h
  calc ‖fun i => u i z‖ = (SequenceAverages.a0 S * aB S (bcB S z)) *
        ((SequenceAverages.a0 S * aB S (bcB S z))⁻¹ * ‖fun i => u i z‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hv.le

include hD in
/-- **The sites within `4L^{j(y)}` of a point `y` of `□̃⁴` lie in `□̃⁹`** (`L^{j(y)}a₀ ≤ s_j/L²`). -/
lemma in9_of_enl4 (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {y : Bp S}
    (hy : y.1 ∈ enl q 4) {p : Fine} (hp : Blocks.dinf p y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1) : p ∈ enl q 9 := by
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hy5 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
  push_cast at hy5
  have hscy : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hp3 := pow_succ_a0_le3 S q.1 hM3
  have hdist : dist (S.ef p) (S.ef y.1) = (Blocks.dinf p y.1 : ℝ) * eta S.L S.k := dist_ef_le_dinf p y.1
  have he : eta S.L S.k = SequenceAverages.a0 S := rfl
  have hpw : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ (by linarith) hscy
  have hp' : (Blocks.dinf p y.1 : ℝ) ≤ 4 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast hp
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
  have hq1 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S ≤ sM S q.1 := by
    have : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S ≤
        (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S * (S.L : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hL2
    linarith
  have hb : dist (S.ef p) (S.ef y.1) ≤ 4 * sM S q.1 := by
    rw [hdist, he]
    calc (Blocks.dinf p y.1 : ℝ) * SequenceAverages.a0 S
        ≤ (4 * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) * SequenceAverages.a0 S := by gcongr; linarith
      _ ≤ 4 * sM S q.1 := by nlinarith
  show dist (S.ef p) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast
  linarith [dist_triangle (S.ef p) (S.ef y.1) (cubeC hM hR (q := q))]

include hD in
lemma aB_le_of_enl4 {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {y : Bp S}
    (hy : y.1 ∈ enl q 4) : aB S y ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := by
  have hs := sM_pos (S := S) q.1
  have hy5 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
  push_cast at hy5
  have hscy : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  unfold aB
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hscy

include hD in
/-- **The blocks of the sites within `2L^{j(y)}` of `y`** when `h_□ ≠ 0` at a site within `2L^{j(y)}` of `y ∈ □̃⁴`:
their centres lie in `□̃⁴`, at the distance `d_F ≤ 4L(3 + L²)` from `y`, with `a_{y'} ≤ L²a_y` (`L ≥ 4`). -/
lemma region3 (hM3 : 3 ≤ S.mM) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hL4 : 4 ≤ S.L)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {y : Bp S} (hy : y.1 ∈ enl q 4) {x₀ : Fine}
    (hx₀ : Blocks.dinf x₀ y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) (h0 : hWDir S hM hR hD q x₀ ≠ 0) {z : Fine}
    (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :
    (bcB S z).1 ∈ enl q 4 ∧ S.dF y.1 (bcB S z).1 ≤ 4 * S.L * (3 + (S.L : ℝ) ^ 2) ∧
      aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y := by
  have hL : (4 : ℝ) ≤ S.L := by exact_mod_cast hL4
  have hs := sM_pos (S := S) q.1
  have hd := near_dist2 hD hM3 hq hy hx₀ h0 2 hz
  push_cast at hd
  have hL16 : (16 : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
  have hfrac : (2 + 2) * sM S q.1 / (S.L : ℝ) ^ 2 ≤ sM S q.1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hL16 hs.le]
  have hL3e : (S.L : ℝ) ^ 3 = S.L * (S.L : ℝ) ^ 2 := by ring
  have hcub : 16 * (S.L : ℝ) ≤ (S.L : ℝ) ^ 3 := by
    rw [hL3e]; nlinarith [mul_le_mul_of_nonneg_left hL16 (by linarith : (0 : ℝ) ≤ S.L)]
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hRMa : 4 * (((2 : ℕ) : ℝ) + 1) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by rw [e2]; linarith
  have hRMd : 4 * (((2 : ℕ) : ℝ) + 1 + (S.L : ℝ) ^ 2) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [e2]
    have : 4 * (2 + 1 + (S.L : ℝ) ^ 2) * S.L = 12 * S.L + 4 * (S.L : ℝ) ^ 3 := by ring
    rw [this]; linarith
  refine ⟨bc_mem_enl4_of_near hD hq (by linarith), ?_, near_aB 2 hRMa hz⟩
  have := near_dF 2 hRMd hz
  push_cast at this
  linarith

omit hD in
/-- `γa_j^{-2} ≤ L²γ(a₀a_y)^{-2}` and `γa_j^{-3} ≤ L³γ(a₀a_y)^{-3}` when `a_y ≤ L·L^j`. -/
lemma sp_pow_bounds {q : Cube S hM hR} {y : Bp S} (haB : aB S y ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ)) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    γ / sp S.L S.k q.1 ^ 2 ≤ (S.L : ℝ) ^ 2 * γ * (SequenceAverages.a0 S * aB S y)⁻¹ ^ 2 ∧
      γ / sp S.L S.k q.1 ^ 3 ≤ (S.L : ℝ) ^ 3 * γ * (SequenceAverages.a0 S * aB S y)⁻¹ ^ 3 := by
  set vb := SequenceAverages.a0 S * aB S y with hvb
  have hvb0 : 0 < vb := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have hvbsp : vb ≤ S.L * sp S.L S.k q.1 := by
    rw [sp_eq_a0]
    have ha0 := SequenceAverages.a0_pos S
    calc vb = SequenceAverages.a0 S * aB S y := rfl
      _ ≤ SequenceAverages.a0 S * ((S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ)) := mul_le_mul_of_nonneg_left haB ha0.le
      _ = _ := by ring
  have key : ∀ k : ℕ, γ / sp S.L S.k q.1 ^ k ≤ (S.L : ℝ) ^ k * γ * vb⁻¹ ^ k := fun k => by
    have h3 : vb ^ k ≤ (S.L * sp S.L S.k q.1) ^ k := pow_le_pow_left₀ hvb0.le hvbsp k
    rw [div_le_iff₀ (by positivity)]
    have e : (S.L : ℝ) ^ k * γ * vb⁻¹ ^ k * sp S.L S.k q.1 ^ k = γ * ((S.L * sp S.L S.k q.1) ^ k * vb⁻¹ ^ k) := by
      ring
    rw [e]
    have h4 : 1 ≤ (S.L * sp S.L S.k q.1) ^ k * vb⁻¹ ^ k := by
      calc (1 : ℝ) = vb ^ k * vb⁻¹ ^ k := by rw [← mul_pow, mul_inv_cancel₀ hvb0.ne', one_pow]
        _ ≤ _ := by gcongr
    calc γ = γ * 1 := (mul_one γ).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hγ
  exact ⟨key 2, key 3⟩

include hD in
/-- **The bounds of `p`, `K`, `ψ` near a site `x` of `Δ(y)`**, `y ∈ □̃⁴`, at a quadruple with `vxSize < γ`. -/
lemma vx_site (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {Φ : Quad S N}
    {β γ : ℝ} (hvx : vxSize q β Φ < γ) {y : Bp S} (hy : y.1 ∈ enl q 4) {x : Fine} (hx : x ∈ (blockOf y : Set Fine)) :
    (∀ μ, ‖Φ.p μ x‖ ≤ γ / sp S.L S.k q.1 ^ 3) ∧
    (∀ μ ν z, near1 x z → ‖Φ.K μ ν z‖ ≤ γ / sp S.L S.k q.1 ^ 2) ∧
    (∀ μ ν ρ σ, ‖Φ.K ρ σ (x - unit _ μ - unit _ ν)‖ ≤ γ / sp S.L S.k q.1 ^ 2) ∧
    (∀ z, near1 x z → ‖Φ.ψ z‖ ≤ γ / sp S.L S.k q.1 ^ 2) ∧
    (∀ p, Blocks.dinf p x ≤ 4 → p ∈ enl q 9) := by
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have hxy : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := blockOf_sub_tilde y hx
  have hpos1 : 1 ≤ S.L ^ S.toDomSeq.sc y.1 := Nat.one_le_pow _ _ S.Lpos
  have d4 : ∀ p, Blocks.dinf p x ≤ 4 → p ∈ enl q 9 := fun p hp => in9_of_enl4 hD hM3 hq hy (by
    have := Blocks.dinf_triangle p x y.1
    omega)
  have hplq : ∀ z, Blocks.dinf z x ≤ 2 → ∀ i : Fin 4 × Fin 4, plaqIn (enl q 9) i z := fun z hz i => by
    have h1 := dinf_add_unit z i.1
    have h2 := dinf_add_unit z i.2
    have h3 := dinf_add_unit (z + unit _ i.1) i.2
    have t1 := Blocks.dinf_triangle (z + unit _ i.1) z x
    have t2 := Blocks.dinf_triangle (z + unit _ i.2) z x
    have t3 := Blocks.dinf_triangle (z + unit _ i.1 + unit _ i.2) (z + unit _ i.1) x
    exact ⟨d4 z (by omega), d4 _ (by omega), d4 _ (by omega), d4 _ (by omega)⟩
  have hx2 : ∀ μ ν, Blocks.dinf (x - unit _ μ - unit _ ν) x ≤ 2 := fun μ ν => by
    have h1 := dinf_sub_unit_le (x - unit _ μ) ν
    have h2 := dinf_sub_unit_le x μ
    have := Blocks.dinf_triangle (x - unit _ μ - unit _ ν) (x - unit _ μ) x
    omega
  refine ⟨fun μ => ?_, fun μ ν z hz => ?_, fun μ ν ρ σ => ?_, fun z hz => ?_, d4⟩
  · have h1 := dinf_add_unit x μ
    have := vx_sup_p hvx (μ := μ) ⟨d4 x (by have := dinf_self_le_one x; omega), d4 _ (by omega)⟩
    rw [le_div_iff₀ (by positivity)]; linarith
  · have := vx_sup_K hvx (hplq z (by have := near1_dinf hz; omega) (μ, ν))
    rw [le_div_iff₀ (by positivity)]; linarith
  · have := vx_sup_K hvx (hplq _ (hx2 μ ν) (ρ, σ))
    rw [le_div_iff₀ (by positivity)]; linarith
  · have := vx_sup_psi hvx (d4 z (by have := near1_dinf hz; omega))
    rw [le_div_iff₀ (by positivity)]; linarith

/-- The constant `c = 2C_{pu}L⁴/M_w` of the differences of `h_□²` (`dfw_hsq_le`). -/
def cpuL (S : SeqDom) : ℝ := 2 * Cpu S.L * (S.L : ℝ) ^ 4 / (S.L : ℝ) ^ S.mM

omit [NeZero N] in
lemma cpuL_nonneg (S : SeqDom) : 0 ≤ cpuL S := by unfold cpuL; have := three_le_Cpu S.L; positivity

include hD in
/-- **`VWHypL` at `(h_□²A, 0)`** at a site `x` of `Δ(y)`, `y ∈ □̃⁴`: `P = γa_j^{-3}`, `K̄ = Ψ = γa_j^{-2}`,
`Λ_A = L²a₀a_yM`, `Λ_{dA} = 2(1 + c)M`, `Λ₀ = Λ₁ = Λ_R = 0`, and the curvature factor of `site_links_plaq`. Where
`h_□` vanishes within `2L^{j(y)}` of `y` the values and differences of `h_□²A` near `x` vanish; otherwise they are
bounded by the field norms of `A` on the blocks of `region3`. -/
theorem A_hyp {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ} (hc : 640 * c ≤ 1) (hM3 : 3 ≤ S.mM)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hL4 : 4 ≤ S.L)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {Φ : Quad S N} (hΦ : Φ ∈ QSmall G c 9 q)
    {β γ : ℝ} (hvx : vxSize q β Φ < γ) (A : Form1 N (SequenceAverages.N0 S)) {y : Bp S} (hy : y.1 ∈ enl q 4)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (3 + (S.L : ℝ) ^ 2) →
      retainedBlockNorm Φ.U β (.field 4) A y' ≤ M)
    {x : Fine} (hx : x ∈ (blockOf y : Set Fine)) :
    VWHypL (PairConcrete.aC S) Φ.U (hhA hD q A) 0 Φ.K Φ.ψ Φ.p x (γ / sp S.L S.k q.1 ^ 3) (γ / sp S.L S.k q.1 ^ 2)
      (γ / sp S.L S.k q.1 ^ 2) ((S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M) 0 0
      (2 * (1 + cpuL S) * M) 0
      ((‖PairConcrete.aC S‖ ^ 2)⁻¹ * (16 * (1 / 16 * (SequenceAverages.a0 S / sp S.L S.k q.1) ^ 2))) := by
  obtain ⟨hP, hK, hK2, hψ, d4⟩ := vx_site hD hM3 hq hvx hy hx
  obtain ⟨hT, hPl⟩ := site_links_plaq hG hc hΦ x (fun p hp => d4 p (by omega))
  have hxy : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := blockOf_sub_tilde y hx
  have hpos1 : 1 ≤ S.L ^ S.toDomSeq.sc y.1 := Nat.one_le_pow _ _ S.Lpos
  have hz2 : ∀ z, Blocks.dinf z x ≤ 1 → Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 := fun z hz => by
    have := Blocks.dinf_triangle z x y.1
    omega
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have ha0 := SequenceAverages.a0_pos S
  have hc0 := cpuL_nonneg S
  have hL : (4 : ℝ) ≤ S.L := by exact_mod_cast hL4
  have hRMs : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (S.L : ℝ) ≤ (S.L : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hδ : 1 / 16 * (SequenceAverages.a0 S / sp S.L S.k q.1) ^ 2 ≤ 1 / 4 := by
    have h1 : SequenceAverages.a0 S / sp S.L S.k q.1 ≤ 1 := by
      rw [div_le_one hsp, sp_eq_a0]
      have : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by linarith)
      nlinarith
    have h0 : 0 ≤ SequenceAverages.a0 S / sp S.L S.k q.1 := by positivity
    nlinarith
  have hvb0 : 0 ≤ SequenceAverages.a0 S * aB S y := mul_nonneg ha0.le (aB_pos S y).le
  have hRHS : 0 ≤ (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M := by positivity
  have hRHS' : 0 ≤ 2 * (1 + cpuL S) * M := by positivity
  have hxm : ∀ μ : Fin 4, Φ.U.val ⟨x, μ, false⟩ = (Φ.U μ (x - unit _ μ))⁻¹ := fun μ => by simp [Config.val]
  -- the values and the differences of `h_□²A` near `x`
  have hvd : (∀ ν z, near1 x z → ‖hhA hD q A ν z‖ ≤ (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M) ∧
      (∀ μ ν, ‖Dfw (PairConcrete.aC S) Φ.U μ (hhA hD q A ν) x‖ ≤ 2 * (1 + cpuL S) * M ∧
        ‖Dbw (PairConcrete.aC S) Φ.U μ (hhA hD q A ν) x‖ ≤ 2 * (1 + cpuL S) * M) := by
    by_cases hnear : ∃ x₀, Blocks.dinf x₀ y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 ∧ hWDir S hM hR hD q x₀ ≠ 0
    · obtain ⟨x₀, hx₀, h0⟩ := hnear
      have hreg := fun z (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) =>
        region3 hD hM3 hRM3 hL4 hq hy hx₀ h0 hz
      have hN : ∀ z, Blocks.dinf z x ≤ 1 → ∀ ν,
          retainedBlockNorm Φ.U β (.field 1) (fun _ => A ν) (bcB S z) ≤ M := fun z hz ν => by
        obtain ⟨h1, h2, -⟩ := hreg z (hz2 z hz)
        exact (field_comp_le Φ.U β A ν _).trans (hMb _ h1 h2)
      have hdf : ∀ z, Blocks.dinf z x ≤ 1 → ∀ μ ν,
          ‖Dfw (PairConcrete.aC S) Φ.U μ (hhA hD q A ν) z‖ ≤ (1 + cpuL S) * M := fun z hz μ ν =>
        (dfw_hsq_le hD hRMs q Φ.U β (A ν) μ z).trans (mul_le_mul_of_nonneg_left (hN z hz ν) (by
          unfold cpuL at hc0; linarith))
      refine ⟨fun ν z hz => ?_, fun μ ν => ⟨?_, ?_⟩⟩
      · have hzx := near1_dinf hz
        obtain ⟨h1, h2, h3⟩ := hreg z (hz2 z hzx)
        have hv := val_le_field Φ.U β A z
        have hA1 : ‖A ν z‖ ≤ ‖fun i => A i z‖ := norm_le_pi_norm (fun i => A i z) ν
        have hNz := hMb _ h1 h2
        calc ‖hhA hD q A ν z‖ ≤ ‖A ν z‖ := norm_hh_le hD q (A ν) z
          _ ≤ SequenceAverages.a0 S * aB S (bcB S z) * retainedBlockNorm Φ.U β (.field 4) A (bcB S z) :=
              hA1.trans hv
          _ ≤ SequenceAverages.a0 S * ((S.L : ℝ) ^ 2 * aB S y) * M := by
              have := field_nonneg Φ.U β A (bcB S z)
              have := (aB_pos S y).le
              gcongr
          _ = _ := by ring
      · have := hdf x (dinf_self_le_one x) μ ν
        linarith
      · rw [dbw_eq, norm_neg, hxm μ]
        have h1 := (hT μ (x - unit _ μ) (Dfw (PairConcrete.aC S) Φ.U μ (hhA hD q A ν) (x - unit _ μ))
          (Or.inr (by rw [sub_add_cancel]; exact near1_self x))).2
        have h2 := hdf (x - unit _ μ) (dinf_sub_unit_le x μ) μ ν
        linarith
    · push_neg at hnear
      have hz0 : ∀ z, Blocks.dinf z x ≤ 1 → ∀ ν, hhA hD q A ν z = 0 := fun z hz ν =>
        hh_zero hD q (A ν) (hnear z (hz2 z hz))
      refine ⟨fun ν z hz => ?_, fun μ ν => ⟨?_, ?_⟩⟩
      · rw [hz0 z (near1_dinf hz) ν, norm_zero]; exact hRHS
      · have e : Dfw (PairConcrete.aC S) Φ.U μ (hhA hD q A ν) x = 0 := by
          simp only [Dfw, hz0 x (dinf_self_le_one x) ν, hz0 _ (dinf_add_unit x μ) ν, sub_zero, smul_zero]
          simp [Ad]
        rw [e, norm_zero]; exact hRHS'
      · have e : Dbw (PairConcrete.aC S) Φ.U μ (hhA hD q A ν) x = 0 := by
          simp only [Dbw, hz0 x (dinf_self_le_one x) ν, hz0 _ (dinf_sub_unit_le x μ) ν, sub_zero, smul_zero]
          simp [Ad]
        rw [e, norm_zero]; exact hRHS'
  exact vwhypL_of (PairConcrete.aC S) Φ.U (hhA hD q A) 0 Φ.K Φ.ψ Φ.p x hδ hP hK hK2 hψ hvd.1
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ _ => by simp [Dfw, Dbw, Ad]) hvd.2
    (by simp [Lap, Dbw, Dfw, Ad]) hPl hT

/-- **`ℒ^{μ,A}_□A = ½k_μ`** at `(A₂, λ₂) = (h_□²A, 0)`. -/
def LmuA (q : Cube S hM hR) (Φ : Quad S N) (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) : Fine → Mat :=
  (1 / 2 : ℂ) • kV (PairConcrete.aC S) Φ.U (hhA hD q A) 0 Φ.K Φ.ψ Φ.p μ

/-- **`ℒ^{0,A}_□A = ½k₀`** at `(A₂, λ₂) = (h_□²A, 0)`. -/
def L0A (q : Cube S hM hR) (Φ : Quad S N) (A : Form1 N (SequenceAverages.N0 S)) : Fine → Mat :=
  (1 / 2 : ℂ) • k0V (PairConcrete.aC S) Φ.U (hhA hD q A) 0 Φ.K Φ.ψ Φ.p

/-- The constant of `ℒ^{μ,A}`. -/
def CmuA (S : SeqDom) : ℝ := 200 * ((S.L : ℝ) ^ 5 + 2 * (S.L : ℝ) ^ 4)

/-- The constant of `ℒ^{0,A}`. -/
def C0A (S : SeqDom) : ℝ := 200 * ((S.L : ℝ) ^ 5 + 4 * (S.L : ℝ) ^ 2 * (1 + cpuL S))

omit [NeZero N] hD in
lemma lmuA_arith {L γ M w vb a0 P Kb : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hw : 0 ≤ w) (ha0 : 0 ≤ a0)
    (ha0vb : a0 ≤ vb) (hvw : vb * w = 1) (hP0 : 0 ≤ P) (hP : P ≤ L ^ 3 * γ * w ^ 3) (hK0 : 0 ≤ Kb)
    (hK : Kb ≤ L ^ 2 * γ * w ^ 2) :
    1 / 2 * (400 * (P * (a0 * (L ^ 2 * vb * M) + 0) + (Kb + Kb) * (L ^ 2 * vb * M + 0))) ≤
      200 * (L ^ 5 + 2 * L ^ 4) * γ * w * M := by
  have hvb : 0 ≤ vb := ha0.trans ha0vb
  have hX : 0 ≤ L ^ 2 * vb * M := by positivity
  calc 1 / 2 * (400 * (P * (a0 * (L ^ 2 * vb * M) + 0) + (Kb + Kb) * (L ^ 2 * vb * M + 0)))
      ≤ 1 / 2 * (400 * (L ^ 3 * γ * w ^ 3 * (vb * (L ^ 2 * vb * M) + 0) +
          (L ^ 2 * γ * w ^ 2 + L ^ 2 * γ * w ^ 2) * (L ^ 2 * vb * M + 0))) := by
        gcongr
    _ = 200 * (L ^ 5 + 2 * L ^ 4) * γ * w * M := by
        linear_combination (200 * L ^ 5 * γ * M * w * (w * vb + 1) + 400 * L ^ 4 * γ * M * w) * hvw

omit [NeZero N] hD in
lemma l0A_arith {L γ M w vb P Kb c Φ : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hw : 0 ≤ w) (hvb : 0 ≤ vb)
    (hc : 0 ≤ c) (hvw : vb * w = 1) (hP0 : 0 ≤ P) (hP : P ≤ L ^ 3 * γ * w ^ 3) (hK0 : 0 ≤ Kb)
    (hK : Kb ≤ L ^ 2 * γ * w ^ 2) :
    1 / 2 * (400 * (P * (L ^ 2 * vb * M + 0) + (Kb + Kb) * (2 * (1 + c) * M + 0 + Φ * 0))) ≤
      200 * (L ^ 5 + 4 * L ^ 2 * (1 + c)) * γ * w ^ 2 * M := by
  have hX : 0 ≤ L ^ 2 * vb * M := by positivity
  have hY : 0 ≤ 2 * (1 + c) * M := by positivity
  calc 1 / 2 * (400 * (P * (L ^ 2 * vb * M + 0) + (Kb + Kb) * (2 * (1 + c) * M + 0 + Φ * 0)))
      ≤ 1 / 2 * (400 * (L ^ 3 * γ * w ^ 3 * (L ^ 2 * vb * M + 0) +
          (L ^ 2 * γ * w ^ 2 + L ^ 2 * γ * w ^ 2) * (2 * (1 + c) * M + 0 + Φ * 0))) := by
        simp only [mul_zero, add_zero]
        gcongr
    _ = 200 * (L ^ 5 + 4 * L ^ 2 * (1 + c)) * γ * w ^ 2 * M := by
        linear_combination (200 * L ^ 5 * γ * M * w ^ 2) * hvw

include hD in
/-- **The bound of `ℒ^{μ,A}_□`**: `‖ℒ^{μ,A}_□A‖_{∞,Δ(y)} ≤ 200(L⁵ + 2L⁴)γ(a₀a_y)^{-1}M` for `y ∈ □̃⁴` (`p = −1`). -/
theorem LmuA_bound {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ} (hc : 640 * c ≤ 1) (hM3 : 3 ≤ S.mM)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hL4 : 4 ≤ S.L)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {Φ : Quad S N} (hΦ : Φ ∈ QSmall G c 9 q)
    {β γ : ℝ} (hγ : 0 ≤ γ) (hvx : vxSize q β Φ < γ) (A : Form1 N (SequenceAverages.N0 S)) {y : Bp S}
    (hy : y.1 ∈ enl q 4) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (3 + (S.L : ℝ) ^ 2) →
      retainedBlockNorm Φ.U β (.field 4) A y' ≤ M) (μ : Fin 4) :
    (sourceKind (N := N) (S := S)).blk Φ.U (LmuA hD q Φ A μ) y ≤
      CmuA S * γ * WalkLocal.vectorBlockSpacing S y.1 ^ (-1 : ℤ) * M := by
  have hvbs : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  have ha0 := SequenceAverages.a0_pos S
  have hvb0 : 0 < SequenceAverages.a0 S * aB S y := mul_pos ha0 (aB_pos S y)
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  obtain ⟨hs2, hs3⟩ := sp_pow_bounds (aB_le_of_enl4 hD hq hy) hγ
  rw [hvbs, zpow_neg, zpow_one]
  have hB0 : 0 ≤ CmuA S * γ * (SequenceAverages.a0 S * aB S y)⁻¹ * M := by unfold CmuA; positivity
  refine supSet_le _ _ hB0 fun x hx => (pi_norm_le_iff_of_nonneg hB0).2 fun _ => ?_
  have h := kV_boundL (A_hyp hD hG hc hM3 hRM3 hL4 hq hΦ hvx A hy hM0 hMb hx) μ
  have ha : ‖PairConcrete.aC S‖ = SequenceAverages.a0 S := by
    rw [PairConcrete.aC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  rw [ha] at h
  change ‖(1 / 2 : ℂ) • kV (PairConcrete.aC S) Φ.U (hhA hD q A) 0 Φ.K Φ.ψ Φ.p μ x‖ ≤ _
  rw [norm_smul]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hh]
  have haB1 : 1 ≤ aB S y := by unfold aB; exact one_le_pow₀ (by exact_mod_cast S.Lpos)
  have ha0vb : SequenceAverages.a0 S ≤ SequenceAverages.a0 S * aB S y := le_mul_of_one_le_right ha0.le haB1
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
  unfold CmuA
  exact lmuA_arith (by positivity) hγ hM0 (inv_nonneg.2 hvb0.le) ha0.le ha0vb (mul_inv_cancel₀ hvb0.ne')
    (by positivity) hs3 (by positivity) hs2

include hD in
/-- **The bound of `ℒ^{0,A}_□`**: `‖ℒ^{0,A}_□A‖_{∞,Δ(y)} ≤ 200(L⁵ + 4L²(1 + c))γ(a₀a_y)^{-2}M` for `y ∈ □̃⁴`
(`p = −2`). -/
theorem L0A_bound {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ} (hc : 640 * c ≤ 1) (hM3 : 3 ≤ S.mM)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hL4 : 4 ≤ S.L)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {Φ : Quad S N} (hΦ : Φ ∈ QSmall G c 9 q)
    {β γ : ℝ} (hγ : 0 ≤ γ) (hvx : vxSize q β Φ < γ) (A : Form1 N (SequenceAverages.N0 S)) {y : Bp S}
    (hy : y.1 ∈ enl q 4) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (3 + (S.L : ℝ) ^ 2) →
      retainedBlockNorm Φ.U β (.field 4) A y' ≤ M) :
    (sourceKind (N := N) (S := S)).blk Φ.U (L0A hD q Φ A) y ≤
      C0A S * γ * WalkLocal.vectorBlockSpacing S y.1 ^ (-2 : ℤ) * M := by
  have hvbs : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  have ha0 := SequenceAverages.a0_pos S
  have hvb0 : 0 < SequenceAverages.a0 S * aB S y := mul_pos ha0 (aB_pos S y)
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have hc0 := cpuL_nonneg S
  obtain ⟨hs2, hs3⟩ := sp_pow_bounds (aB_le_of_enl4 hD hq hy) hγ
  rw [hvbs, zpow_neg, zpow_ofNat, ← inv_pow]
  have hB0 : 0 ≤ C0A S * γ * (SequenceAverages.a0 S * aB S y)⁻¹ ^ 2 * M := by unfold C0A; positivity
  refine supSet_le _ _ hB0 fun x hx => (pi_norm_le_iff_of_nonneg hB0).2 fun _ => ?_
  have hΦ0 : 0 ≤ (‖PairConcrete.aC S‖ ^ 2)⁻¹ * (16 * (1 / 16 * (SequenceAverages.a0 S / sp S.L S.k q.1) ^ 2)) := by
    positivity
  have h := k0V_boundL (A_hyp hD hG hc hM3 hRM3 hL4 hq hΦ hvx A hy hM0 hMb hx) hΦ0
  change ‖(1 / 2 : ℂ) • k0V (PairConcrete.aC S) Φ.U (hhA hD q A) 0 Φ.K Φ.ψ Φ.p x‖ ≤ _
  rw [norm_smul]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hh]
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
  unfold C0A
  exact l0A_arith (by positivity) hγ hM0 (inv_nonneg.2 hvb0.le) hvb0.le hc0 (mul_inv_cancel₀ hvb0.ne')
    (by positivity) hs3 (by positivity) hs2

end WalkFamilies
end CoreLean

end
