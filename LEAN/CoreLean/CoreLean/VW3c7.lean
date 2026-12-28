module

public import CoreLean.DW2a
public import CoreLean.VW3c5
public import CoreLean.VW3c6

@[expose] public section

/-! # `lem:vertex-walks`, term (c): `𝓜_□λ = (i[K, h_□²λ], i[ψ, h_□²λ], ½m̃(h_□²λ))`

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (c) and (e) (l. 10185, 10195–10199): the first two
components are commutator pieces (`comm_bound`, each at most `K_cL²γ(a₀a_y)^{-2}M` after the factor `(a₀a_y)^{-1}`); the
third, `½m̃` at `λ₂ = h_□²λ`, is bounded at the sites `x` of `Δ(y)` by `norm_mTilde_le` with
`P = γa_j^{-3}`, `K̄ = Ψ = γa_j^{-2}`, `Λ₀ = L²a₀a_yM` (`hsq_sup`) and `Λ₁ = 2(1 + 2C_{pu}L⁴/M_w)M` (`dfw_hsq_le`, and
`D^*_νg(x) = -Ad_{𝐔(x, x - e_ν)}D_νg(x - e_ν)`, `dbw_eq`), the transports of the links at `x` at most doubling norms
(the frame); with `a_j^{-1} ≤ L(a₀a_y)^{-1}` and `a₀ ≤ a₀a_y` this is `C_m̃γ(a₀a_y)^{-2}M`, `p = -2` (`M_bound`).
* `dbw_eq`, `mtK`, `M_bound`. -/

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

/-- `D^*_νf(x) = -Ad_{𝐔(x, x - e_ν)}D_νf(x - e_ν)`. -/
lemma dbw_eq {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (ν : Fin 4) (f : Form0 N n) (x : Site n) :
    Dbw a U ν f x = -Ad (U.val ⟨x, ν, false⟩) (Dfw a U ν f (x - unit n ν)) := by
  have hv : U.val ⟨x, ν, false⟩ = (U ν (x - unit n ν))⁻¹ := by simp [Config.val]
  simp only [Dbw, Dfw, sub_add_cancel]
  rw [hv, Ad_smul, Ad_sub, Ad_inv_Ad]
  module

/-- The constant of the third component of `𝓜_□`. -/
def mtK (S : SeqDom) : ℝ :=
  33 * ((S.L : ℝ) ^ 3 * ((S.L : ℝ) ^ 2 + 2 * (1 + 2 * Cpu S.L * (S.L : ℝ) ^ 4 / (S.L : ℝ) ^ S.mM)) +
    4 * (S.L : ℝ) ^ 2 * (1 + 2 * Cpu S.L * (S.L : ℝ) ^ 4 / (S.L : ℝ) ^ S.mM))

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

include hD in
/-- **The sites at the distance `KL^{j(y)}` from `y`** lie within `⅔s_j + (K + 2)s_j/L²` of the centre when `y ∈ □̃⁴` and
`h_□ ≠ 0` at a site within `2L^{j(y)}` of `y`. -/
lemma near_dist2 (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {y : Bp S}
    (hy : y.1 ∈ enl q 4) {x₀ : Fine} (hx₀ : Blocks.dinf x₀ y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1)
    (h0 : hWDir S hM hR hD q x₀ ≠ 0) (K : ℕ) {p : Fine} (hp : Blocks.dinf p y.1 ≤ K * S.L ^ S.toDomSeq.sc y.1) :
    dist (S.ef p) (cubeC hM hR (q := q)) ≤ 2 / 3 * sM S q.1 + (K + 2) * sM S q.1 / (S.L : ℝ) ^ 2 := by
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hy5 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
  push_cast at hy5
  have hscy : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hx0c := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hpx : Blocks.dinf p x₀ ≤ (K + 2) * S.L ^ ((q.1 : ℕ) + 1) := by
    have ht := Blocks.dinf_triangle p y.1 x₀
    rw [Blocks.dinf_comm y.1 x₀] at ht
    have hpw : S.L ^ S.toDomSeq.sc y.1 ≤ S.L ^ ((q.1 : ℕ) + 1) := Nat.pow_le_pow_right S.Lpos hscy
    have : K * S.L ^ S.toDomSeq.sc y.1 ≤ K * S.L ^ ((q.1 : ℕ) + 1) := Nat.mul_le_mul_left K hpw
    nlinarith
  have hdist : dist (S.ef p) (S.ef x₀) = (Blocks.dinf p x₀ : ℝ) * eta S.L S.k := dist_ef_le_dinf p x₀
  have he : eta S.L S.k = SequenceAverages.a0 S := rfl
  have hp3 := pow_succ_a0_le3 S q.1 hM3
  have hL2 : (0 : ℝ) < (S.L : ℝ) ^ 2 := by positivity
  have hpx' : (Blocks.dinf p x₀ : ℝ) ≤ (K + 2) * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by exact_mod_cast hpx
  have hK0 : (0 : ℝ) ≤ K + 2 := by positivity
  have hbound : dist (S.ef p) (S.ef x₀) ≤ (K + 2) * sM S q.1 / (S.L : ℝ) ^ 2 := by
    rw [hdist, he, le_div_iff₀ hL2]
    calc (Blocks.dinf p x₀ : ℝ) * SequenceAverages.a0 S * (S.L : ℝ) ^ 2
        ≤ (K + 2) * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S * (S.L : ℝ) ^ 2 := by gcongr
      _ = (K + 2) * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S * (S.L : ℝ) ^ 2) := by ring
      _ ≤ (K + 2) * sM S q.1 := by gcongr
  have := dist_triangle (S.ef p) (S.ef x₀) (cubeC hM hR (q := q))
  linarith

include hD in
/-- **The region at `y`** when `h_□ ≠ 0` at a site within `2L^{j(y)}` of `y`: as `region_setup`, with the field norms
at `U` of the blocks of the sites within `L^{j(y)}` of `y`. -/
theorem region_setup2 (hM3 : 3 ≤ S.mM) (hLT : 10 < S.L ^ S.mT)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (U V : Config N (SequenceAverages.N0 S))
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = U μ x)
    {β : ℝ} (u : Fine → Mat) (y : Bp S) (hy : y.1 ∈ enl q 4) {x₀ : Fine}
    (hx₀ : Blocks.dinf x₀ y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) (h0 : hWDir S hM hR hD q x₀ ≠ 0) {M : ℝ}
    (hMb : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (2 + (S.L : ℝ) ^ 2) →
      retainedBlockNorm U β (.field 1) (fun _ => u) y' ≤ M) :
    (∀ μ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf (x + unit _ μ) y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → U μ x = V μ x) ∧
    (∀ z, z ∈ blockTilde y →
      retainedBlockNorm V β (.field 1) (fun _ => u) (bcB S z) ≤ M ∧ aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y) ∧
    (∀ z, Blocks.dinf z y.1 ≤ 1 * S.L ^ S.toDomSeq.sc y.1 →
      retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S z) ≤ M ∧ aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y) ∧
    aB S y ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) ∧
    (∀ p, Blocks.dinf p y.1 ≤ 3 * S.L ^ S.toDomSeq.sc y.1 → p ∈ enl q 9) := by
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hs := sM_pos (S := S) q.1
  have hLL : (9 : ℝ) ≤ S.L * S.L := by nlinarith
  have hL3e : (S.L : ℝ) ^ 3 = (S.L * S.L) * S.L := by ring
  have hRM4 : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : (4 : ℝ) * S.L ≤ 8 * (S.L : ℝ) ^ 3 := by rw [hL3e]; nlinarith
    linarith
  have hRM1 : (1 + (S.L : ℝ) ^ 2) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : (1 + (S.L : ℝ) ^ 2) * S.L ≤ 8 * (S.L : ℝ) ^ 3 := by rw [hL3e]; nlinarith
    linarith
  have hRM2 : 4 * ((1 : ℕ) + 1 + (S.L : ℝ) ^ 2) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : 4 * ((1 : ℕ) + 1 + (S.L : ℝ) ^ 2) * S.L ≤ 8 * (S.L : ℝ) ^ 3 := by
      have e : ((1 : ℕ) : ℝ) = 1 := by norm_num
      rw [e, hL3e]; nlinarith
    linarith
  have hRM8 : 4 * (((1 : ℕ) : ℝ) + 1) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : (8 : ℝ) * S.L ≤ 8 * (S.L : ℝ) ^ 3 := by rw [hL3e]; nlinarith
    have e : (4 : ℝ) * (((1 : ℕ) : ℝ) + 1) = 8 := by norm_num
    rw [e]; linarith
  have hy5 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
  push_cast at hy5
  have hscy : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hin : ∀ (K : ℕ) (p : Fine), K ≤ 3 * S.L ^ 2 → Blocks.dinf p y.1 ≤ K * S.L ^ S.toDomSeq.sc y.1 →
      p ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 := by
    intro K p hK hp
    have hd := near_dist2 hD hM3 hq hy hx₀ h0 K hp
    have hK' : (K : ℝ) + 2 ≤ 5 * (S.L : ℝ) ^ 2 := by
      have : (K : ℝ) ≤ 3 * (S.L : ℝ) ^ 2 := by exact_mod_cast hK
      nlinarith
    have hfrac : ((K : ℝ) + 2) * sM S q.1 / (S.L : ℝ) ^ 2 ≤ 5 * sM S q.1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    show dist (S.ef p) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  have h1L : 1 ≤ 3 * S.L ^ 2 := by have := Nat.one_le_pow 2 S.L S.Lpos; omega
  have h3L : 3 ≤ 3 * S.L ^ 2 := by have := Nat.one_le_pow 2 S.L S.Lpos; omega
  have hball : ∀ μ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf (x + unit _ μ) y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → U μ x = V μ x := fun μ x h1 h2 =>
    (hUV μ x (hin 1 x h1L (by simpa using h1)) (hin 1 _ h1L (by simpa using h2))).symm
  have hbc : ∀ z, Blocks.dinf z y.1 ≤ 1 * S.L ^ S.toDomSeq.sc y.1 → (bcB S z).1 ∈ enl q 4 := fun z hz => by
    have hd := near_dist2 hD hM3 hq hy hx₀ h0 1 hz
    have hfrac : (((1 : ℕ) : ℝ) + 2) * sM S q.1 / (S.L : ℝ) ^ 2 ≤ sM S q.1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      nlinarith
    exact bc_mem_enl4_of_near hD hq (by linarith)
  have hUreg : ∀ z, Blocks.dinf z y.1 ≤ 1 * S.L ^ S.toDomSeq.sc y.1 →
      retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S z) ≤ M ∧ aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y :=
    fun z hz => ⟨hMb _ (hbc z hz) ((near_dF 1 hRM2 hz).trans (by push_cast; nlinarith)), near_aB 1 hRM8 hz⟩
  refine ⟨hball, fun z hz => ⟨?_, (hUreg z (by have : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 := hz; omega)).2⟩,
    hUreg, ?_, fun p hp => ?_⟩
  · have hz' : Blocks.dinf z y.1 ≤ 1 * S.L ^ S.toDomSeq.sc y.1 := by
      have : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 := hz; omega
    have hzb : Blocks.dinf z (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc z := by
      refine (dinf_bc_le z).trans ?_
      unfold Blocks.half
      omega
    have hsc : S.toDomSeq.sc (bcB S z).1 = S.toDomSeq.sc z :=
      (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S z) (SFBounds.mem_blk_bc S z)).symm
    have hscz' : S.L ^ S.toDomSeq.sc z ≤ S.L ^ 2 * S.L ^ S.toDomSeq.sc y.1 := by
      have h := (hUreg z hz').2
      unfold aB at h
      rw [hsc] at h
      exact_mod_cast h
    have hball' : ∀ μ x, Blocks.dinf x (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc (bcB S z).1 →
        Blocks.dinf (x + unit _ μ) (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc (bcB S z).1 → U μ x = V μ x := by
      intro μ x h1 h2
      have hzy : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 := hz
      have hK : ∀ w, Blocks.dinf w (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc (bcB S z).1 →
          Blocks.dinf w y.1 ≤ (3 * S.L ^ 2) * S.L ^ S.toDomSeq.sc y.1 := by
        intro w hw
        have := Blocks.dinf_triangle w (bcB S z).1 y.1
        have hbz : Blocks.dinf (bcB S z).1 y.1 ≤ Blocks.dinf (bcB S z).1 z + Blocks.dinf z y.1 :=
          Blocks.dinf_triangle _ z _
        rw [Blocks.dinf_comm (bcB S z).1 z] at hbz
        rw [hsc] at hw
        have hpos : 1 ≤ S.L ^ S.toDomSeq.sc y.1 := Nat.one_le_pow _ _ S.Lpos
        have hL2 : 1 ≤ S.L ^ 2 := Nat.one_le_pow _ _ S.Lpos
        nlinarith
      exact (hUV μ x (hin _ x le_rfl (hK x h1)) (hin _ _ le_rfl (hK _ h2))).symm
    rw [← fieldNorm_congr hLT β (bcB S z) u hball']
    exact (hUreg z hz').1
  · unfold aB
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hscy
  · have := hin 3 p h3L hp
    show dist (S.ef p) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    have h5 : dist (S.ef p) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1 := this
    push_cast at h5 ⊢
    linarith

include hD in
/-- **The third component of `𝓜_□`** at the sites of `Δ(y)`: `‖½m̃(h_□²λ)‖ ≤ 33(P(Λ₀ + a₀Λ₁) + 2K̄Λ₁)` with
`P = γa_j^{-3}`, `K̄ = γa_j^{-2}`, `Λ₀ = L²a₀a_yM`, `Λ₁ = 2(1 + 2C_{pu}L⁴/M_w)M` (`norm_mTilde_le`). -/
theorem mt_piece (hLT : 10 < S.L ^ S.mT) (hRMs : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {q : Cube S hM hR}
    (Φ : Quad S N) (V : Config N (SequenceAverages.N0 S)) {β γ : ℝ} (hγ : 0 ≤ γ) (hvx : vxSize q β Φ < γ)
    (u : Fine → Mat) (y : Bp S) (hV : VectorBlockTransports S V y 2) {M : ℝ} (hM0 : 0 ≤ M)
    (hball : ∀ μ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf (x + unit _ μ) y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → Φ.U μ x = V μ x)
    (hregU : ∀ z, Blocks.dinf z y.1 ≤ 1 * S.L ^ S.toDomSeq.sc y.1 →
      retainedBlockNorm Φ.U β (.field 1) (fun _ => u) (bcB S z) ≤ M ∧ aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y)
    (hin9 : ∀ p, Blocks.dinf p y.1 ≤ 3 * S.L ^ S.toDomSeq.sc y.1 → p ∈ enl q 9) :
    let g := hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u)
    let c := 2 * Cpu S.L * (S.L : ℝ) ^ 4 / (S.L : ℝ) ^ S.mM
    let vb := SequenceAverages.a0 S * aB S y
    supSet ((1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J g) (blockOf y : Set Fine) ≤
      33 * (γ / sp S.L S.k q.1 ^ 3 * ((S.L : ℝ) ^ 2 * vb * M + SequenceAverages.a0 S * (2 * (1 + c) * M)) +
        (γ / sp S.L S.k q.1 ^ 2 + γ / sp S.L S.k q.1 ^ 2) * (2 * (1 + c) * M)) := by
  intro g c vb
  have ha0 := SequenceAverages.a0_pos S
  have hc0 : 0 ≤ c := by have := three_le_Cpu S.L; positivity
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have hdinfp : ∀ z (μ : Fin 4), Blocks.dinf (z + unit _ μ) y.1 ≤ Blocks.dinf z y.1 + 1 := fun z μ => by
    have := Blocks.dinf_triangle (z + unit _ μ) z y.1
    have := dinf_add_unit z μ
    omega
  have hpos1 : 1 ≤ S.L ^ S.toDomSeq.sc y.1 := Nat.one_le_pow _ _ S.Lpos
  have hplaq : ∀ (i : Fin 4 × Fin 4) z, Blocks.dinf z y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      plaqIn (enl q 9) i z := fun i z hz => by
    have h1 := hdinfp z i.1
    have h2 := hdinfp z i.2
    have h3 := hdinfp (z + unit _ i.1) i.2
    exact ⟨hin9 z (by omega), hin9 _ (by omega), hin9 _ (by omega), hin9 _ (by omega)⟩
  have hhalf : ∀ x ∈ (blockOf y : Set Fine), ∀ μ : Fin 4,
      Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ Blocks.dinf (x + unit _ μ) y.1 ≤ 1 * S.L ^ S.toDomSeq.sc y.1 ∧
        Blocks.dinf (x - unit _ μ) y.1 ≤ 1 * S.L ^ S.toDomSeq.sc y.1 := by
    intro x hx μ
    have h1 : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := blockOf_sub_tilde y hx
    have hp := Blocks.dinf_triangle (x + unit _ μ) x y.1
    have hm := Blocks.dinf_triangle (x - unit _ μ) x y.1
    have ha := dinf_add_unit x μ
    have hs : Blocks.dinf (x - unit _ μ) x ≤ 1 := by
      have := dinf_add_unit (x - unit _ μ) μ
      rw [sub_add_cancel, Blocks.dinf_comm] at this
      exact this
    refine ⟨h1, ?_, ?_⟩ <;> omega
  have hsp2 : 0 < sp S.L S.k q.1 ^ 2 := by positivity
  have hsp3 : 0 < sp S.L S.k q.1 ^ 3 := by positivity
  have hvbn : 0 ≤ vb := mul_nonneg ha0.le (by unfold aB; positivity)
  have hB0 : 0 ≤ 33 * (γ / sp S.L S.k q.1 ^ 3 * ((S.L : ℝ) ^ 2 * vb * M + SequenceAverages.a0 S * (2 * (1 + c) * M)) +
      (γ / sp S.L S.k q.1 ^ 2 + γ / sp S.L S.k q.1 ^ 2) * (2 * (1 + c) * M)) := by
    have h1 : 0 ≤ γ / sp S.L S.k q.1 ^ 3 := div_nonneg hγ hsp3.le
    have h2 : 0 ≤ γ / sp S.L S.k q.1 ^ 2 := div_nonneg hγ hsp2.le
    have h3 : 0 ≤ (S.L : ℝ) ^ 2 * vb * M := mul_nonneg (mul_nonneg (by positivity) hvbn) hM0
    have h4 : 0 ≤ 2 * (1 + c) * M := mul_nonneg (by linarith) hM0
    have h5 : 0 ≤ SequenceAverages.a0 S * (2 * (1 + c) * M) := mul_nonneg ha0.le h4
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg h1 (add_nonneg h3 h5)) (mul_nonneg (add_nonneg h2 h2) h4))
  refine supSet_le _ _ hB0 fun x hx => (pi_norm_le_iff_of_nonneg hB0).2 fun μ => ?_
  obtain ⟨hx1, hxp, -⟩ := hhalf x hx μ
  have hxt : x ∈ blockTilde y := hx1
  have hxl : Blocks.dinf x y.1 ≤ 1 * S.L ^ S.toDomSeq.sc y.1 := by omega
  -- the transports of the links at `x`
  have hTx : ∀ (b : Bond (SequenceAverages.N0 S)), b.site = x → V.val b = Φ.U.val b →
      ∀ Z : Mat, ‖Ad (Φ.U.val b) Z‖ ≤ 2 * ‖Z‖ := fun b hb heq Z => by
    have hT := hV x [b] (Or.inl hx1) ⟨hb, trivial⟩ (by simp only [List.length_singleton]; omega) Z
    have hh : V.hol [b] = V.val b := by simp [Config.hol]
    rwa [hh, heq] at hT
  have hTf : ∀ Z : Mat, ‖Ad (Φ.U μ x) Z‖ ≤ 2 * ‖Z‖ := fun Z => by
    have hl : Φ.U μ x = V μ x := hball μ x (by omega) (by omega)
    have := hTx ⟨x, μ, true⟩ rfl (by simp [Config.val, hl]) Z
    simpa [Config.val] using this
  have hTb : ∀ ν, ∀ Z : Mat, ‖Ad (Φ.U.val ⟨x, ν, false⟩) Z‖ ≤ 2 * ‖Z‖ := fun ν Z => by
    have hm := (hhalf x hx ν).2.2
    have hl : Φ.U ν (x - unit _ ν) = V ν (x - unit _ ν) :=
      hball ν _ (by omega) (by rw [sub_add_cancel]; omega)
    exact hTx ⟨x, ν, false⟩ rfl (by simp [Config.val, hl]) Z
  -- the inputs of `norm_mTilde_le`
  have hP : ‖Φ.p μ x‖ ≤ γ / sp S.L S.k q.1 ^ 3 := by
    have := vx_sup_p hvx (μ := μ) ⟨hin9 x (by omega), hin9 _ (by omega)⟩
    rw [le_div_iff₀ hsp3]; linarith
  have hl0 : ‖g x‖ ≤ (S.L : ℝ) ^ 2 * vb * M :=
    hsq_sup hD q Φ.U β u y (fun z hz => hregU z (by
      have : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 := hz; omega)) hxt
  have hdf : ∀ ν (z : Fine), Blocks.dinf z y.1 ≤ 1 * S.L ^ S.toDomSeq.sc y.1 →
      ‖Dfw (PairConcrete.aC S) Φ.U ν g z‖ ≤ (1 + c) * M := fun ν z hz =>
    (dfw_hsq_le hD hRMs q Φ.U β u ν z).trans (mul_le_mul_of_nonneg_left (hregU z hz).1 (by positivity))
  have hl1f : ‖Dfw (PairConcrete.aC S) Φ.U μ g x‖ ≤ 2 * (1 + c) * M := by
    have := hdf μ x hxl; nlinarith
  have hl1b : ∀ ν, ν ≠ μ → ‖Dbw (PairConcrete.aC S) Φ.U ν g x‖ ≤ 2 * (1 + c) * M := fun ν _ => by
    rw [dbw_eq, norm_neg]
    have h1 := hTb ν (Dfw (PairConcrete.aC S) Φ.U ν g (x - unit _ ν))
    have h2 := hdf ν (x - unit _ ν) (hhalf x hx ν).2.2
    nlinarith
  have hKx : ∀ ν, ν ≠ μ → ‖Φ.K ν μ x‖ ≤ γ / sp S.L S.k q.1 ^ 2 ∧
      ‖Φ.K ν μ (x - unit _ ν)‖ ≤ γ / sp S.L S.k q.1 ^ 2 := fun ν _ => by
    have h1 := vx_sup_K hvx (hplaq (ν, μ) x (by omega))
    have h2 := vx_sup_K hvx (hplaq (ν, μ) (x - unit _ ν) (by have := (hhalf x hx ν).2.2; omega))
    refine ⟨?_, ?_⟩ <;> rw [le_div_iff₀ hsp2] <;> linarith
  have hψx : ‖Φ.ψ x‖ ≤ γ / sp S.L S.k q.1 ^ 2 ∧ ‖Φ.ψ (x + unit _ μ)‖ ≤ γ / sp S.L S.k q.1 ^ 2 := by
    have h1 := vx_sup_psi hvx (hin9 x (by omega))
    have h2 := vx_sup_psi hvx (hin9 (x + unit _ μ) (by omega))
    refine ⟨?_, ?_⟩ <;> rw [le_div_iff₀ hsp2] <;> linarith
  have hm := norm_mTilde_le (PairConcrete.aC S) (PairConcrete.aC_ne S) Φ.U Φ.K Φ.ψ Φ.p g μ x hP hl0 hl1b hl1f
    hKx hψx (fun ν _ Z => hTb ν Z) hTf
  have ha : ‖PairConcrete.aC S‖ = SequenceAverages.a0 S := by
    rw [PairConcrete.aC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  rw [ha] at hm
  change ‖(1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p
    (Ds2 (PairConcrete.aC S) Φ.U Φ.K + D0 (PairConcrete.aC S) Φ.U Φ.ψ + Φ.p) g μ x‖ ≤ _
  rw [norm_smul]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hh]
  linarith

/-- The arithmetic of the bound of term (c). -/
lemma mt_arith {L γ M c K vb w a0 A2 A3 : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hw : 0 ≤ w) (ha0 : 0 ≤ a0) (ha0vb : a0 ≤ vb) (hvw : vb * w = 1) (hA2 : A2 ≤ L ^ 2 * γ * w ^ 2)
    (hA3 : A3 ≤ L ^ 3 * γ * w ^ 3) (hA2' : 0 ≤ A2) (hA3' : 0 ≤ A3) :
    33 * (A3 * (L ^ 2 * vb * M + a0 * (2 * (1 + c) * M)) + (A2 + A2) * (2 * (1 + c) * M)) + 2 * K * A2 * M ≤
      (2 * K * L ^ 2 + 33 * (L ^ 3 * (L ^ 2 + 2 * (1 + c)) + 4 * L ^ 2 * (1 + c))) * γ * w ^ 2 * M := by
  have hvb : 0 ≤ vb := ha0.trans ha0vb
  have hw3 : w ^ 3 * vb = w ^ 2 := by
    calc w ^ 3 * vb = w ^ 2 * (vb * w) := by ring
      _ = w ^ 2 := by rw [hvw, mul_one]
  have hcM : 0 ≤ (1 + c) * M := by positivity
  calc 33 * (A3 * (L ^ 2 * vb * M + a0 * (2 * (1 + c) * M)) + (A2 + A2) * (2 * (1 + c) * M)) + 2 * K * A2 * M
      ≤ 33 * (L ^ 3 * γ * w ^ 3 * (L ^ 2 * vb * M + vb * (2 * (1 + c) * M)) +
        (L ^ 2 * γ * w ^ 2 + L ^ 2 * γ * w ^ 2) * (2 * (1 + c) * M)) + 2 * K * (L ^ 2 * γ * w ^ 2) * M := by
        gcongr
    _ = (2 * K * L ^ 2 + 33 * (L ^ 3 * (L ^ 2 + 2 * (1 + c)) + 4 * L ^ 2 * (1 + c))) * γ * w ^ 2 * M := by
        linear_combination (33 * L ^ 3 * γ * (L ^ 2 * M + 2 * (1 + c) * M)) * hw3


include hD in
/-- **The bound of term (c)**: `[𝓜_□λ]_y ≤ (2K_cL² + C_m̃)γ(a₀a_y)^{-2}M`. -/
theorem M_bound (hM3 : 3 ≤ S.mM) (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (Φ : Quad S N) (V : Config N (SequenceAverages.N0 S))
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = Φ.U μ x)
    (hV : ∀ y : Bp S, VectorBlockTransports S V y 2) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ)
    (hvx : vxSize q β Φ < γ) (u : Fine → Mat) (y : Bp S) (hy : y.1 ∈ enl q 4) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (2 + (S.L : ℝ) ^ 2) →
      retainedBlockNorm Φ.U β (.field 1) (fun _ => u) y' ≤ M) :
    let g := hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u)
    (divKind (N := N) (S := S) β).blk Φ.U ((fun μ ν x => I • brk (Φ.K μ ν x) (g x)),
      (fun x => I • brk (Φ.ψ x) (g x)), (1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J g) y ≤
      (2 * commK S * (S.L : ℝ) ^ 2 + mtK S) * γ * WalkLocal.vectorBlockSpacing S y.1 ^ (-2 : ℤ) * M := by
  intro g
  have hvbs : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  have ha0 := SequenceAverages.a0_pos S
  have haB0 := aB_pos S y
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have hvb0 : 0 < SequenceAverages.a0 S * aB S y := mul_pos ha0 haB0
  set c := 2 * Cpu S.L * (S.L : ℝ) ^ 4 / (S.L : ℝ) ^ S.mM with hc
  have hc0 : 0 ≤ c := by have := three_le_Cpu S.L; positivity
  have hK0 : 0 ≤ commK S := by unfold commK; have := three_le_Cpu S.L; positivity
  have hmt0 : 0 ≤ mtK S := by unfold mtK; have := three_le_Cpu S.L; positivity
  have hRhs : 0 ≤ (2 * commK S * (S.L : ℝ) ^ 2 + mtK S) * γ * WalkLocal.vectorBlockSpacing S y.1 ^ (-2 : ℤ) * M := by
    rw [hvbs]
    have : 0 ≤ (SequenceAverages.a0 S * aB S y) ^ (-2 : ℤ) := zpow_nonneg hvb0.le _
    positivity
  have hLL : (9 : ℝ) ≤ S.L * S.L := by nlinarith
  have hL3e : (S.L : ℝ) ^ 3 = (S.L * S.L) * S.L := by ring
  have hRM4 : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : (4 : ℝ) * S.L ≤ 8 * (S.L : ℝ) ^ 3 := by rw [hL3e]; nlinarith
    linarith
  have hRM1 : (1 + (S.L : ℝ) ^ 2) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : (1 + (S.L : ℝ) ^ 2) * S.L ≤ 8 * (S.L : ℝ) ^ 3 := by rw [hL3e]; nlinarith
    linarith
  have hRM2 : 4 * ((1 : ℕ) + 1 + (S.L : ℝ) ^ 2) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : 4 * ((1 : ℕ) + 1 + (S.L : ℝ) ^ 2) * S.L ≤ 8 * (S.L : ℝ) ^ 3 := by
      have e : ((1 : ℕ) : ℝ) = 1 := by norm_num
      rw [e, hL3e]; nlinarith
    linarith
  have hRMs : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith
  have hhalf : ∀ x ∈ (blockOf y : Set Fine), ∀ μ : Fin 4,
      Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ Blocks.dinf (x + unit _ μ) y.1 ≤ 1 * S.L ^ S.toDomSeq.sc y.1 ∧
        Blocks.dinf (x - unit _ μ) y.1 ≤ 1 * S.L ^ S.toDomSeq.sc y.1 := by
    intro x hx μ
    have h1 : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := blockOf_sub_tilde y hx
    have hp := Blocks.dinf_triangle (x + unit _ μ) x y.1
    have hm := Blocks.dinf_triangle (x - unit _ μ) x y.1
    have ha := dinf_add_unit x μ
    have hs : Blocks.dinf (x - unit _ μ) x ≤ 1 := by
      have := dinf_add_unit (x - unit _ μ) μ
      rw [sub_add_cancel, Blocks.dinf_comm] at this
      exact this
    refine ⟨h1, ?_, ?_⟩ <;> omega
  -- the case where `h_□` vanishes within `2L^{j(y)}` of `y`
  by_cases hnear : ∃ x₀, Blocks.dinf x₀ y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 ∧ hWDir S hM hR hD q x₀ ≠ 0
  swap
  · push_neg at hnear
    have hg0 : ∀ z, Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 → g z = 0 := fun z hz => by
      change ((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • u z) = 0
      rw [hnear z hz, Complex.ofReal_zero, zero_smul]
    have hzt : ∀ z, z ∈ blockTilde y → g z = 0 := fun z hz => hg0 z (by
      have : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 := hz; omega)
    have hm0 : ∀ x ∈ (blockOf y : Set Fine), ∀ μ,
        ((1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J g) μ x = 0 := by
      intro x hx μ
      obtain ⟨h1, -, -⟩ := hhalf x hx μ
      have hx0 : g x = 0 := hg0 x (by omega)
      have hxp : g (x + unit _ μ) = 0 := hg0 _ (by have := (hhalf x hx μ).2.1; omega)
      have hxm : ∀ ν, g (x - unit _ ν) = 0 := fun ν => hg0 _ (by have := (hhalf x hx ν).2.2; omega)
      simp only [Pi.smul_apply, mTilde, Dbw, Dfw, hx0, hxp, hxm, brk, Ad]
      simp
    have hA : supSet ((1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J g) (blockOf y : Set Fine) ≤ 0 :=
      supSet_le _ _ le_rfl fun x hx => by
        rw [show (fun μ => ((1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J g) μ x) = 0 from
          funext fun μ => hm0 x hx μ, norm_zero]
    have hpart : ∀ {ι : Type} [Fintype ι] (X : ι → Fine → Mat),
        supSet (fun i z => I • brk (X i z) (g z)) (blockTilde y) ≤ 0 ∧
          localHolder Φ.U β (fun i z => I • brk (X i z) (g z)) y ≤ 0 := by
      intro ι _ X
      refine ⟨supSet_le _ _ le_rfl fun z hz => ?_, Real.sSup_le ?_ le_rfl⟩
      · rw [show (fun i => I • brk (X i z) (g z)) = 0 from funext fun i => by simp [hzt z hz, brk], norm_zero]
      · rintro t ⟨i, x, x', π, hx, hx', -, -, rfl⟩
        simp [hzt x hx, hzt x' hx', brk, Ad]
    have hK := hpart (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2)
    have hψ := hpart (fun _ : Unit => Φ.ψ)
    refine le_trans ?_ hRhs
    change supSet ((1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J g) (blockOf y : Set Fine) +
      (SequenceAverages.a0 S * aB S y)⁻¹ *
        (supSet (fun i : Fin 4 × Fin 4 => fun x => I • brk (Φ.K i.1 i.2 x) (g x)) (blockTilde y) +
          localHolder Φ.U β (fun i : Fin 4 × Fin 4 => fun x => I • brk (Φ.K i.1 i.2 x) (g x)) y +
          supSet (fun _ : Unit => fun x => I • brk (Φ.ψ x) (g x)) (blockTilde y) +
          localHolder Φ.U β (fun _ : Unit => fun x => I • brk (Φ.ψ x) (g x)) y) ≤ 0
    have hinv : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ := inv_nonneg.2 hvb0.le
    nlinarith [hK.1, hK.2, hψ.1, hψ.2]
  obtain ⟨x₀, hx₀, h0⟩ := hnear
  have hMb' : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (2 + (S.L : ℝ) ^ 2) →
      retainedBlockNorm Φ.U β (.field 1) (fun _ => u) y' ≤ M := hMb
  obtain ⟨hball, hregV, hregU, haB, hin9⟩ := region_setup2 hD hM3 hLT hRM3 hq Φ.U V hUV u y hy hx₀ h0 hMb'
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have haB1 : 1 ≤ aB S y := by unfold aB; exact one_le_pow₀ hL1
  have ha0vb : SequenceAverages.a0 S ≤ SequenceAverages.a0 S * aB S y := by nlinarith
  have hvbsp : SequenceAverages.a0 S * aB S y ≤ S.L * sp S.L S.k q.1 := by rw [sp_eq_a0]; nlinarith
  set vb := SequenceAverages.a0 S * aB S y with hvb
  -- the pieces with `K` and `ψ`
  have hdinfp : ∀ z (μ : Fin 4), Blocks.dinf (z + unit _ μ) y.1 ≤ Blocks.dinf z y.1 + 1 := fun z μ => by
    have := Blocks.dinf_triangle (z + unit _ μ) z y.1
    have := dinf_add_unit z μ
    omega
  have hpos1 : 1 ≤ S.L ^ S.toDomSeq.sc y.1 := Nat.one_le_pow _ _ S.Lpos
  have hplaq : ∀ (i : Fin 4 × Fin 4) z, Blocks.dinf z y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      plaqIn (enl q 9) i z := fun i z hz => by
    have h1 := hdinfp z i.1
    have h2 := hdinfp z i.2
    have h3 := hdinfp (z + unit _ i.1) i.2
    exact ⟨hin9 z (by omega), hin9 _ (by omega), hin9 _ (by omega), hin9 _ (by omega)⟩
  have hKpiece := comm_bound hD hLT hRM3 q V hβ0 hβ1 u y (hV y) hM0 hregV haB I
    (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) hγ
    (fun i z hz => vx_sup_K hvx (hplaq i z (by have : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 := hz; omega)))
    (fun i x x' π hx hx' hne hπ hd => by
      have hx1 : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := hx
      have hx1' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 := hx'
      have hpath : pathIn (enl q 9) π := fun b hb => by
        obtain ⟨h1, h2⟩ := path_in_cube (Blocks.DomSeq.sc_le _ _) hLT hπ hx1 hx1' b hb
        exact ⟨hin9 _ (by omega), hin9 _ (by omega)⟩
      have := vx_hold_K hvx (μ := i.1) (ν := i.2) (hplaq i x (by omega)) (hplaq i x' (by omega)) hne hd hπ hpath
      rwa [hol_congr_ball hLT y hball hπ hx1 hx1'] at this)
  have hψpiece := comm_bound hD hLT hRM3 q V hβ0 hβ1 u y (hV y) hM0 hregV haB I (fun (_ : Unit) => Φ.ψ) hγ
    (fun _ z hz => vx_sup_psi hvx (hin9 z (by have : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 := hz; omega)))
    (fun _ x x' π hx hx' hne hπ hd => by
      have hx1 : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := hx
      have hx1' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 := hx'
      have hpath : pathIn (enl q 9) π := fun b hb => by
        obtain ⟨h1, h2⟩ := path_in_cube (Blocks.DomSeq.sc_le _ _) hLT hπ hx1 hx1' b hb
        exact ⟨hin9 _ (by omega), hin9 _ (by omega)⟩
      have := vx_hold_psi hvx (hin9 x (by omega)) (hin9 x' (by omega)) hne hd hπ hpath
      rwa [hol_congr_ball hLT y hball hπ hx1 hx1'] at this)
  have hlocK : localHolder Φ.U β (fun i : Fin 4 × Fin 4 => fun x => I • brk (Φ.K i.1 i.2 x) (g x)) y =
      localHolder V β (fun i : Fin 4 × Fin 4 => fun x => I • brk (Φ.K i.1 i.2 x) (g x)) y :=
    localHolder_congr hLT y hball _ β
  have hlocψ : localHolder Φ.U β (fun _ : Unit => fun x => I • brk (Φ.ψ x) (g x)) y =
      localHolder V β (fun _ : Unit => fun x => I • brk (Φ.ψ x) (g x)) y := localHolder_congr hLT y hball _ β
  have hmt : supSet ((1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J g) (blockOf y : Set Fine) ≤
      33 * (γ / sp S.L S.k q.1 ^ 3 * ((S.L : ℝ) ^ 2 * vb * M + SequenceAverages.a0 S * (2 * (1 + c) * M)) +
        (γ / sp S.L S.k q.1 ^ 2 + γ / sp S.L S.k q.1 ^ 2) * (2 * (1 + c) * M)) :=
    mt_piece hD hLT hRMs Φ V hγ hvx u y (hV y) hM0 hball hregU hin9
  -- the assembly
  have hI : ‖(I : ℂ)‖ = 1 := Complex.norm_I
  rw [hI, one_mul] at hKpiece hψpiece
  have hsum : supSet ((1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J g) (blockOf y : Set Fine) +
      vb⁻¹ * (supSet (fun i : Fin 4 × Fin 4 => fun x => I • brk (Φ.K i.1 i.2 x) (g x)) (blockTilde y) +
        localHolder Φ.U β (fun i : Fin 4 × Fin 4 => fun x => I • brk (Φ.K i.1 i.2 x) (g x)) y +
        supSet (fun _ : Unit => fun x => I • brk (Φ.ψ x) (g x)) (blockTilde y) +
        localHolder Φ.U β (fun _ : Unit => fun x => I • brk (Φ.ψ x) (g x)) y) ≤
      33 * (γ / sp S.L S.k q.1 ^ 3 * ((S.L : ℝ) ^ 2 * vb * M + SequenceAverages.a0 S * (2 * (1 + c) * M)) +
        (γ / sp S.L S.k q.1 ^ 2 + γ / sp S.L S.k q.1 ^ 2) * (2 * (1 + c) * M)) +
      2 * commK S * (γ / sp S.L S.k q.1 ^ 2) * M := by
    rw [hlocK, hlocψ]
    have hinv : 0 ≤ vb⁻¹ := inv_nonneg.2 hvb0.le
    have hpieces : supSet (fun i : Fin 4 × Fin 4 => fun x => I • brk (Φ.K i.1 i.2 x) (g x)) (blockTilde y) +
        localHolder V β (fun i : Fin 4 × Fin 4 => fun x => I • brk (Φ.K i.1 i.2 x) (g x)) y +
        supSet (fun _ : Unit => fun x => I • brk (Φ.ψ x) (g x)) (blockTilde y) +
        localHolder V β (fun _ : Unit => fun x => I • brk (Φ.ψ x) (g x)) y ≤
        2 * (commK S * (γ / sp S.L S.k q.1 ^ 2) * vb * M) := by linarith
    have h2 : vb⁻¹ * (2 * (commK S * (γ / sp S.L S.k q.1 ^ 2) * vb * M)) =
        2 * commK S * (γ / sp S.L S.k q.1 ^ 2) * M := by field_simp
    exact add_le_add hmt ((mul_le_mul_of_nonneg_left hpieces hinv).trans h2.le)
  change supSet ((1 / 2 : ℂ) • mTilde (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p Φ.J g) (blockOf y : Set Fine) +
      (SequenceAverages.a0 S * aB S y)⁻¹ *
        (supSet (fun i : Fin 4 × Fin 4 => fun x => I • brk (Φ.K i.1 i.2 x) (g x)) (blockTilde y) +
          localHolder Φ.U β (fun i : Fin 4 × Fin 4 => fun x => I • brk (Φ.K i.1 i.2 x) (g x)) y +
          supSet (fun _ : Unit => fun x => I • brk (Φ.ψ x) (g x)) (blockTilde y) +
          localHolder Φ.U β (fun _ : Unit => fun x => I • brk (Φ.ψ x) (g x)) y) ≤ _
  refine hsum.trans ?_
  have hs2 : γ / sp S.L S.k q.1 ^ 2 ≤ (S.L : ℝ) ^ 2 * γ * vb⁻¹ ^ 2 := inv_sp_sq_le q y haB hγ
  have hs3 : γ / sp S.L S.k q.1 ^ 3 ≤ (S.L : ℝ) ^ 3 * γ * vb⁻¹ ^ 3 := by
    have h3 : vb ^ 3 ≤ (S.L * sp S.L S.k q.1) ^ 3 := pow_le_pow_left₀ hvb0.le hvbsp 3
    rw [div_le_iff₀ (by positivity)]
    have e : (S.L : ℝ) ^ 3 * γ * vb⁻¹ ^ 3 * sp S.L S.k q.1 ^ 3 = γ * ((S.L * sp S.L S.k q.1) ^ 3 * vb⁻¹ ^ 3) := by
      ring
    rw [e]
    have h4 : 1 ≤ (S.L * sp S.L S.k q.1) ^ 3 * vb⁻¹ ^ 3 := by
      calc (1 : ℝ) = vb ^ 3 * vb⁻¹ ^ 3 := by rw [← mul_pow, mul_inv_cancel₀ hvb0.ne', one_pow]
        _ ≤ _ := by gcongr
    calc γ = γ * 1 := (mul_one γ).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hγ
  have hz : WalkLocal.vectorBlockSpacing S y.1 ^ (-2 : ℤ) = vb⁻¹ ^ 2 := by
    rw [hvbs, zpow_neg, zpow_ofNat, inv_pow]
  rw [hz]
  unfold mtK
  exact mt_arith (by positivity) hγ hM0 hc0 hK0 (inv_nonneg.2 hvb0.le) ha0.le ha0vb (mul_inv_cancel₀ hvb0.ne')
    hs2 hs3 (by positivity) (by positivity)

end WalkFamilies
end CoreLean

end
