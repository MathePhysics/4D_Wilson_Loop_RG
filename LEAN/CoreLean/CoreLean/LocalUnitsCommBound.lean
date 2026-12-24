module

public import CoreLean.LocalUnitsCommInputs

@[expose] public section

/-! # `lem:local-units`(iii): the bound of the commutator part of `𝒱_□`

BALABAN_CORE.tex, l. 10051: with `m_h = C_h(M_wa_j)^{-1}`, `lem:vector-commutator`(i) gives
`‖K(h_□)v‖ ≤ C_cm m_h(sup‖∇_𝐔v‖ + a_j^{-1}sup‖v‖)` at the bonds of the domain, the suprema over the sites within `2La_j`,
and the Green bounds of `v` bound the suprema. Here, at a bond `(x, μ)` of `Ω_D` and a pair of `𝔔_u(□)` given by the
frame `𝐔 = (e^{iB})^u` on `□̃⁵`, the smallness on `□̃⁹`, and the kernel bound of `Q` at the layer bonds near `□`:
`‖K(h_□)v(x, μ)‖ ≤ 3C_cm(C_h/s_j)·A/ā²`, where `ā = a₀L^{j−1}` and `A` bounds the Green norm of `v` at the frame `V`
(`commutator_at_pair`).

* The values: `ā‖v(z)‖ ≤ A` within `3s_j` of the centre (`green_value_le`), and the forward differences at the frame
  `ā²‖D_Vv(z)‖ ≤ A` (`green_diff_le`); `D_𝐔v = D_Vv` where `𝐔 = V` near the domain of `v` (`Dfw_frame_eq`), and a backward
  difference is a transported forward difference at a neighbour (`Dbw_eq_neg_Ad_Dfw`), the transport changing the norm by
  at most `2` (`link_two_of_frame`).
* The constant `C_h = unitCh` bounds both the first differences of `h_□` (in the unit `a₀/s_j`) and the second ones (in
  the unit `a₀²/s_j²`), `hWDir_lip`, `hWDir_second_sh`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The constant of the first and second differences of `h_□`: `K_h + K₂L²`. -/
def unitCh (C1 C2 : ℝ) (L : ℕ) : ℝ :=
  unitKh C1 L + (1000 * C2 + 6000000 * max C1 3 ^ 2) * (L : ℝ) ^ 2

omit [NeZero N] in
/-- **The wide stencil of a bond where `h_□` is active**: if `h_□(z) ≠ 0` at a site `z` of the stencil of `x`, every `w`
with `|w − x|_∞ ≤ 2L·L^j + 3` lies within `(5/6)s_j` of the centre of `□`. -/
lemma stencil_wide_near (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) {q : Cube S hM hR}
    {x z w : Site (SequenceAverages.N0 S)} (hz : z ∈ retainedVectorStencil q.1 x)
    (h0 : hWDir S hM hR hD q z ≠ 0) (hw : Blocks.dinf w x ≤ 2 * S.L * S.L ^ (q.1 : ℕ) + 3) :
    dist (S.ef w) (cubeC hM hR (q := q)) ≤ 5 / 6 * sM S q.1 := by
  have hzc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hzx : Blocks.dinf z x ≤ 2 * S.L * S.L ^ (q.1 : ℕ) := hz
  have hwz : Blocks.dinf w z ≤ 2 * (2 * S.L * S.L ^ (q.1 : ℕ) + 3) := by
    have ht := Blocks.dinf_triangle w x z
    rw [Blocks.dinf_comm x z] at ht
    omega
  have hd : dist (S.ef w) (S.ef z) ≤ 2 * (sM S q.1 / 12) := by
    rw [dist_ef_le_dinf]
    have h1 : (Blocks.dinf w z : ℝ) ≤ 2 * ((2 * S.L * S.L ^ (q.1 : ℕ) + 3 : ℕ) : ℝ) := by exact_mod_cast hwz
    have h2 := mul_le_mul_of_nonneg_right h1 (eta_pos (k := S.k) S.Lpos).le
    have h3 := stencil_scale_le hML q.1
    have e3 : 2 * ((2 * S.L * S.L ^ (q.1 : ℕ) + 3 : ℕ) : ℝ) * eta S.L S.k =
        2 * (((2 * S.L * S.L ^ (q.1 : ℕ) + 3 : ℕ) : ℝ) * SequenceAverages.a0 S) := by
      rw [mul_assoc]
    linarith
  have t := dist_triangle (S.ef w) (S.ef z) (cubeC hM hR (q := q))
  linarith

include hme heM in
/-- **The values of the Green field near the centre**: `a₀L^{j−1}‖v(z)‖ ≤ A` within `3s_j` of the centre, if the Green
norm of `v` at the frame `V` (weight `1`) is at most `A`. -/
lemma green_value_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (V : Config N (SequenceAverages.N0 S)) (v : Form1 N (SequenceAverages.N0 S)) {A : ℝ}
    (hFA : landauFieldNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V (fun _ => 1) v ≤ A)
    (i : Fin 4) {z : Site (SequenceAverages.N0 S)} (hz : dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) * ‖v i z‖ ≤ A := by
  have h1 := landauValue_sample_le (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
    (fun _ => 1) (-1) v i z
  have h2 : landauValueNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (fun _ => 1) (-1) v ≤ landauFieldNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
        V (fun _ => 1) v := le_max_left _ _
  have hsp := spacing_ge_near hme heM hD hq hm hz
  have hw : landauSiteWeight (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (fun _ => 1) z = 1 := rfl
  rw [hw, one_mul, show (-(-1 : ℝ)) = 1 by norm_num, Real.rpow_one] at h1
  exact (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans (h1.trans (h2.trans hFA))

include hme heM in
/-- **The forward differences of the Green field at the frame near the centre**: `(a₀L^{j−1})²‖D_{V,μ}v(z)‖ ≤ A`
within `3s_j` of the centre. -/
lemma green_diff_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (V : Config N (SequenceAverages.N0 S)) (v : Form1 N (SequenceAverages.N0 S)) {A : ℝ}
    (hFA : landauFieldNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V (fun _ => 1) v ≤ A)
    (μ i : Fin 4) {z : Site (SequenceAverages.N0 S)} (hz : dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2 * ‖Dfw (PairConcrete.aC S) V μ (v i) z‖ ≤ A := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hā : 0 < SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) :=
    mul_pos (SequenceAverages.a0_pos S) (pow_pos (by exact_mod_cast S.Lpos) _)
  have h1 := landauValue_sample_le (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
    (fun _ => 1) (-2) (fun j : Fin 4 × Fin 4 =>
      Dfw (PairConcrete.aC (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) V j.1 (v j.2)) (μ, i) z
  have h2 : landauValueNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (fun _ => 1) (-2) (fun j : Fin 4 × Fin 4 =>
        Dfw (PairConcrete.aC (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) V j.1 (v j.2)) ≤
      landauFieldNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
        V (fun _ => 1) v := le_max_right _ _
  have hsp := spacing_ge_near hme heM hD hq hm hz
  have hw : landauSiteWeight (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (fun _ => 1) z = 1 := rfl
  rw [hw, one_mul, show (-(-2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hā.le hsp 2) (norm_nonneg _)).trans (h1.trans (h2.trans hFA))

include hme heM in
/-- **The commutator part of `𝒱_□` at a bond of `Ω_D`** (core l. 10051): at a pair given by the frame
`𝐔 = (e^{iB})^u` on `□̃⁵` (`‖B‖ ≤ 1/4`), small on `□̃⁹`, with the kernel bound of `Q` at the layer bonds near `□`, and for
a field `v` which vanishes off a set `D_d` near which `𝐔` agrees with a configuration `V` at which the Green norm of `v`
is at most `A`: `‖(K(h_□)v)(x, μ)‖ ≤ 3C_cm(C_h/s_j)·A/(a₀L^{j−1})²`. -/
theorem commutator_at_pair {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hmM : 2 ≤ S.mM)
    (U V : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (B : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hB : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B μ x‖ ≤ ε)
    (hU : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      U.val b = ((RetainedUnit.W2 (0 : Form1 N _) B).gauge u).val b)
    {α α₁ cs : ℝ} (hα : 0 ≤ α) (hα₁ : 0 ≤ α₁) (hSmall : WalkLocal.SmallOn G S q.1 (enl q 9) U α α₁)
    (hSum : α + α₁ ≤ cs) (hcs : 640 * cs ≤ 1)
    (hQb : ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 →
      ∀ A : Form1 N (SequenceAverages.N0 S), ‖SFBounds.Qat S U A (BlockFormDirichlet.LayerBump.rowIndex S c)‖ ≤
        2 * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ *
          ∑ b ∈ SFBounds.Bq S c.scale (BlockFormDirichlet.LayerBump.initialFine S c) c.1.2.2, ‖A b.2 b.1‖)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    {CΔ C_Q : ℝ} (hCΔ : 252 * (N * Real.sqrt N) ≤ CΔ) (hC_Q : 16 ≤ C_Q)
    (Dd : Set (Site (SequenceAverages.N0 S))) (hUV : ∀ μ x, x ∈ nearD S Dd → U μ x = V μ x)
    (v : Form1 N (SequenceAverages.N0 S)) (hv0 : ∀ i z, z ∉ Dd → v i z = 0) {A : ℝ} (hA0 : 0 ≤ A)
    (hFA : landauFieldNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V (fun _ => 1) v ≤ A)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ) :
    ‖retainedVectorCommutator hG U (hWDir S hM hR hD q) v μ x‖ ≤
      3 * retainedVectorCommutatorConstant S.L N CΔ C_Q * (unitCh C1 C2 S.L / sM S q.1) *
        (A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2) := by
  classical
  have hs := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hā : 0 < SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) :=
    mul_pos ha0 (pow_pos (by exact_mod_cast S.Lpos) _)
  have hKh0 : 0 ≤ unitKh C1 S.L := by
    unfold unitKh
    have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    positivity
  have hK20 : 0 ≤ (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 2 := by positivity
  have hCh : 0 ≤ unitCh C1 C2 S.L := add_nonneg hKh0 hK20
  have hKh : unitKh C1 S.L ≤ unitCh C1 C2 S.L := le_add_of_nonneg_right hK20
  have hK2 : (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 2 ≤ unitCh C1 C2 S.L :=
    le_add_of_nonneg_left hKh0
  have hm0 : 0 ≤ unitCh C1 C2 S.L / sM S q.1 := div_nonneg hCh hs.le
  have hCΔ0 : 0 ≤ CΔ := (by positivity : (0 : ℝ) ≤ 252 * (N * Real.sqrt N)).trans hCΔ
  have hCQ0 : 0 ≤ C_Q := by linarith
  have hRMr : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  -- the first differences of `h_□`
  have hLip : ∀ x z, |hWDir S hM hR hD q x - hWDir S hM hR hD q z| ≤
      SequenceAverages.a0 S * (unitCh C1 C2 S.L / sM S q.1) * (Blocks.dinf x z : ℝ) := by
    intro x z
    have h1 := hWDir_lip S hM hR hD hC10 hC1 q x z
    have h2 : unitKh C1 S.L / sM S q.1 * ((Blocks.dinf x z : ℝ) * eta S.L S.k) ≤
        unitCh C1 C2 S.L / sM S q.1 * ((Blocks.dinf x z : ℝ) * eta S.L S.k) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKh hs.le)
        (mul_nonneg (Nat.cast_nonneg _) (eta_pos (k := S.k) S.Lpos).le)
    have e2 : unitCh C1 C2 S.L / sM S q.1 * ((Blocks.dinf x z : ℝ) * eta S.L S.k) =
        SequenceAverages.a0 S * (unitCh C1 C2 S.L / sM S q.1) * (Blocks.dinf x z : ℝ) := by
      rw [show SequenceAverages.a0 S = eta S.L S.k from rfl]
      ring
    exact h1.trans (h2.trans_eq e2)
  -- the second differences of `h_□` at `x`
  have hSecond : ∀ (b₁ : Bool) κ₁ (b₂ : Bool) κ₂,
      |hWDir S hM hR hD q (x + sh b₁ κ₁ + sh b₂ κ₂) - hWDir S hM hR hD q (x + sh b₁ κ₁) -
          hWDir S hM hR hD q (x + sh b₂ κ₂) + hWDir S hM hR hD q x| ≤
        SequenceAverages.a0 S ^ 2 * (unitCh C1 C2 S.L / sM S q.1 / sM S q.1) := by
    intro b₁ κ₁ b₂ κ₂
    refine (hWDir_second_sh hD hC10 hC1 hC20 hC2 q hx.1 b₁ κ₁ b₂ κ₂).trans ?_
    have e : (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 2 * SequenceAverages.a0 S ^ 2 / sM S q.1 ^ 2 =
        SequenceAverages.a0 S ^ 2 *
          ((1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 2 / sM S q.1 / sM S q.1) := by
      rw [div_div, ← pow_two]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hK2 hs.le) hs.le) (sq_nonneg _)
  -- where `h_□` is active on the stencil, the stencil and its neighbours lie in `□̃⁵`
  have hact : (∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0) →
      ∀ w, Blocks.dinf w x ≤ 2 * S.L * S.L ^ (q.1 : ℕ) + 3 →
        w ∈ enl q 5 ∧ dist (S.ef w) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
    rintro ⟨z, hz, h0⟩ w hw
    have h := stencil_wide_near hD hML hz h0 hw
    exact ⟨mem_enl5_of_near (by linarith), by linarith⟩
  have hLink : (∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0) →
      ∀ ν z (Z : Mat), Blocks.dinf z x ≤ 2 → ‖Ad (U ν z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν z)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
    intro ha ν z Z hz
    have h1 := (hact ha z (by omega)).1
    have h2 := (hact ha (z + unit _ ν) (by have := dinf_add_unit_le S z x ν; omega)).1
    exact RetainedUnit.link_two_of_frame U u hu (enl q 5) B hε hε1 hB hU h1 h2 Z
  have hQ : (∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0) →
      ∀ (w : Form1 N (SequenceAverages.N0 S)) (c : ℕ × Site (SequenceAverages.N0 S) × Fin 4), c ∈ QB S →
        (x, μ) ∈ SFBounds.Bq S c.1 c.2.1 c.2.2 →
        ‖SFBounds.Qat S U w c‖ ≤ 2 * (((S.L : ℝ) ^ c.1) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq S c.1 c.2.1 c.2.2, ‖w b.2 b.1‖ := by
    rintro ⟨z, hz, h0⟩
    have hxc := stencil_active_near hD hML hz h0 (w := x) (by rw [dinf_self'']; omega)
    exact hQ_of_layer hD hq hRMr hmM U μ (by linarith) hQb
  -- the curvature row
  have hN1 : 1 < SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]
    have hpow := Nat.one_le_pow (S.mT + S.k) S.L S.Lpos
    omega
  have haj : SequenceAverages.a0 S ≤ sp S.L S.k q.1 := by
    show _ ≤ (S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S
    exact le_mul_of_one_le_left ha0.le (one_le_pow₀ hL1)
  have hCurvature : ∀ (A' : Form1 N (SequenceAverages.N0 S)) {M : ℝ}, 0 ≤ M → (∀ ν z, ‖A' ν z‖ ≤ M) →
      (∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0) →
      ‖(hWDir S hM hR hD q x : ℂ) • hessOp' (PairConcrete.aC S) hG U A' μ x -
          hessOp' (PairConcrete.aC S) hG U (HL (hWDir S hM hR hD q) A') μ x‖ ≤
        CΔ * (unitCh C1 C2 S.L / sM S q.1) * (sp S.L S.k q.1)⁻¹ * M := by
    intro A' M hM0 hA' ha
    have h9 : ∀ w, Blocks.dinf w x ≤ 3 → w ∈ enl q 9 := fun w hw => by
      have h := (hact ha w (by omega)).2
      show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
      push_cast
      linarith
    refine retained_vector_curvature_commutator_bound_loc hG hN1 U (hWDir S hM hR hD q) A' μ x haj hm0 hM0 hCΔ
      (fun ν z _ => hA' ν z) (fun z hz => ?_) (fun ν z Z hz => (hLink ha ν z Z (by omega)).1)
      (fun i k y _ hc => ?_)
    · have h := hLip x z
      rw [Blocks.dinf_comm] at hz
      have hz' : (Blocks.dinf x z : ℝ) ≤ 2 := by exact_mod_cast hz
      calc _ ≤ _ := h
        _ ≤ SequenceAverages.a0 S * (unitCh C1 C2 S.L / sM S q.1) * 2 :=
            mul_le_mul_of_nonneg_left hz' (mul_nonneg ha0.le hm0)
        _ = _ := by ring
    · obtain ⟨hy, hi, hk⟩ := retained_vector_plaquette_starts_near hc
      have hik3 : Blocks.dinf (y + unit _ i + unit _ k) x ≤ 3 := by
        have := dinf_add_unit_le S (y + unit _ i) x k
        omega
      exact retained_vector_commutator_plaquette hG U hα hα₁ hSmall hSum hcs i k y
        (h9 y (by omega)) (h9 _ (by omega)) (h9 _ (by omega)) (h9 _ hik3)
  have hPw := retained_vector_commutator_pointwise_loc hG hM hR hD hq hML hRM (hn_of_mM S hmM) U hCh hCΔ0 hC_Q
    μ x hx hLip (fun _ => hSecond) hLink hQ hCurvature v
  have hC : 0 ≤ retainedVectorCommutatorConstant S.L N CΔ C_Q := by
    unfold retainedVectorCommutatorConstant
    exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hCΔ0)) (mul_nonneg (by positivity) hCQ0)
  by_cases ha : ∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0
  · -- the suprema over the stencil
    have hMv : retainedVectorRegionNorm v (retainedVectorStencil q.1 x) ≤
        A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) := by
      apply Real.sSup_le _ (div_nonneg hA0 hā.le)
      rintro t ⟨ν, z, hz, rfl⟩
      have hzx : Blocks.dinf z x ≤ 2 * S.L * S.L ^ (q.1 : ℕ) := hz
      have hz3 := (hact ha z (by omega)).2
      rw [le_div_iff₀ hā, mul_comm]
      exact green_value_le hme heM hD hq hm V v hFA ν hz3
    have hfw : ∀ κ ν w, Blocks.dinf w x ≤ 2 * S.L * S.L ^ (q.1 : ℕ) + 3 →
        ‖Dfw (PairConcrete.aC S) U κ (v ν) w‖ ≤ A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2 := by
      intro κ ν w hw
      rw [Dfw_frame_eq S hUV (PairConcrete.aC S) κ (hv0 ν) w, le_div_iff₀ (pow_pos hā 2), mul_comm]
      exact green_diff_le hme heM hD hq hm V v hFA κ ν (hact ha w hw).2
    have hA2 : 0 ≤ A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2 :=
      div_nonneg hA0 (sq_nonneg _)
    have hMd : retainedVectorRegionDerivativeNorm U v (retainedVectorStencil q.1 x) ≤
        2 * (A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2) := by
      apply Real.sSup_le _ (by linarith)
      rintro t ⟨b, κ, ν, z, hz, rfl⟩
      have hzx : Blocks.dinf z x ≤ 2 * S.L * S.L ^ (q.1 : ℕ) := hz
      cases b
      · show ‖Dbw (PairConcrete.aC S) U κ (v ν) z‖ ≤ _
        rw [WalkFamilies.Dbw_eq_neg_Ad_Dfw, norm_neg]
        have hzm : Blocks.dinf (z - unit _ κ) x ≤ 2 * S.L * S.L ^ (q.1 : ℕ) + 3 := by
          have h1 := SFBounds.dinf_add_unit' S (z - unit _ κ) κ
          rw [sub_add_cancel, Blocks.dinf_comm] at h1
          have h2 := Blocks.dinf_triangle (z - unit _ κ) z x
          omega
        have hl := (RetainedUnit.link_two_of_frame U u hu (enl q 5) B hε hε1 hB hU
          (hact ha _ hzm).1 (by rw [sub_add_cancel]; exact (hact ha z (by omega)).1)
          (Dfw (PairConcrete.aC S) U κ (v ν) (z - unit _ κ))).2
        have := hfw κ ν _ hzm
        linarith
      · show ‖Dfw (PairConcrete.aC S) U κ (v ν) z‖ ≤ _
        have := hfw κ ν z (by omega)
        linarith
    refine hPw.1.trans ?_
    have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos S.Lpos _
    have hajā : SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) ≤ sp S.L S.k q.1 := by
      show _ ≤ (S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le _ _)) ha0.le
    have h1 : (sp S.L S.k q.1)⁻¹ * retainedVectorRegionNorm v (retainedVectorStencil q.1 x) ≤
        A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2 := by
      calc (sp S.L S.k q.1)⁻¹ * retainedVectorRegionNorm v (retainedVectorStencil q.1 x)
          ≤ (sp S.L S.k q.1)⁻¹ * (A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1))) :=
            mul_le_mul_of_nonneg_left hMv (inv_nonneg.2 hsp.le)
        _ ≤ (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1))⁻¹ *
              (A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1))) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hā hajā) (div_nonneg hA0 hā.le)
        _ = A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2 := by
            rw [inv_mul_eq_div, div_div, ← pow_two]
    have h2 : retainedVectorRegionDerivativeNorm U v (retainedVectorStencil q.1 x) +
        (sp S.L S.k q.1)⁻¹ * retainedVectorRegionNorm v (retainedVectorStencil q.1 x) ≤
        3 * (A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2) := by
      linarith
    calc retainedVectorCommutatorConstant S.L N CΔ C_Q * (unitCh C1 C2 S.L / sM S q.1) *
          (retainedVectorRegionDerivativeNorm U v (retainedVectorStencil q.1 x) +
            (sp S.L S.k q.1)⁻¹ * retainedVectorRegionNorm v (retainedVectorStencil q.1 x))
        ≤ retainedVectorCommutatorConstant S.L N CΔ C_Q * (unitCh C1 C2 S.L / sM S q.1) *
            (3 * (A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hm0)
      _ = _ := by ring
  · have h0 : ∀ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z = 0 :=
      fun z hz => not_not.mp fun hh => ha ⟨z, hz, hh⟩
    rw [hPw.2 h0, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hm0) (div_nonneg hA0 (sq_nonneg _))

end WalkFamilies
end CoreLean

end
