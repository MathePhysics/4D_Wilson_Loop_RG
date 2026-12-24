module

public import CoreLean.LocalUnitsEnvelopes
public import CoreLean.LocalUnitsUnits
public import CoreLean.RetainedLandauDivergenceInverse
public import CoreLean.RetainedDivergenceOperators

@[expose] public section

/-! # `lem:local-units`(iii): the source `𝔰'` of the unit and its norm

BALABAN_CORE.tex, l. 10047: for a source in divergence form `𝔰 = (K, ψ, p)` with `[𝔰]_{y'} ≤ M` at the points of
`𝐁 ∩ □̃⁴`, the source `𝔰' = (h_□K, h_□ψ, h_□p + c)` of `h_□f_𝔰 = f_{𝔰'}` (`leibniz_current`) has the norm
`eq:divergence-source-norm` for the local sequence of `□` (regarded with the block size `M_sf`), with the weight `1` and
the transports of the frame `V`, at most a constant times `(a₀L^{j+1})³M`.

The ingredients: the transports of `𝐔 = (e^{iB})^u` along one bond change norms by a factor at most `5`
(`norm_Ad_val_frame_le`); every site within `3s_j` of the centre of `□` has the scale at most `j + 1` and lies in the
block of a point of `𝐁 ∩ □̃⁴` (`point_env`); a point of `𝐁` of the local sequence whose cube meets `{h_□ ≠ 0}` is a point
of `𝐁` with the same scale (`cubeTR_point`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AverageHolo RelativeAverage RegularAverages WalkLocal

variable {N : ℕ} [NeZero N] {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The transports of `(e^{iB})^u`**, `u` unitary, `‖B‖ ≤ ε`, change norms by at most `1 + 2(e^{|γ|ε} − 1)e^{|γ|ε}`. -/
lemma norm_Ad_hol_gauge_le (u : Site n → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (B : Form1 N n) {ε : ℝ} (hB : ‖B‖ ≤ ε) (γ : List (Bond n)) (z : Site n) (hγ : Chain z γ) (Z : Mat) :
    ‖Ad (((W2 (0 : Form1 N n) B).gauge u).hol γ) Z‖ ≤
      (1 + 2 * (Real.exp (γ.length * ε) - 1) * Real.exp (γ.length * ε)) * ‖Z‖ := by
  rw [hol_gauge _ u γ z hγ, Ad_mul, Ad_mul, SupportCont.opNorm_Ad_unitary (hu z)]
  set Z' := Ad (u (endpt z γ))⁻¹ Z
  have hZ' : ‖Z'‖ = ‖Z‖ := by
    have hinv : (((u (endpt z γ))⁻¹ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      SupportCont.unitary_inv (hu (endpt z γ))
    exact SupportCont.opNorm_Ad_unitary hinv Z
  have h1 := norm_Ad_W2_hol_sub' B hB γ Z'
  rw [hZ'] at h1
  calc ‖Ad ((W2 (0 : Form1 N n) B).hol γ) Z'‖ = ‖(Ad ((W2 (0 : Form1 N n) B).hol γ) Z' - Z') + Z'‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖Ad ((W2 (0 : Form1 N n) B).hol γ) Z' - Z'‖ + ‖Z'‖ := norm_add_le _ _
    _ ≤ 2 * (Real.exp (γ.length * ε) - 1) * Real.exp (γ.length * ε) * ‖Z‖ + ‖Z‖ := by
        rw [hZ']
        exact add_le_add h1 le_rfl
    _ = _ := by ring

/-- **The localized bound**: if `U = (e^{iB})^u` on the bonds of `Q`, `u` unitary, `‖B‖ ≤ ε` there, and the bonds of
`γ` have both ends in `Q`, then `‖Ad_{U(γ)}Z‖ ≤ (1 + 2(e^{|γ|ε} − 1)e^{|γ|ε})‖Z‖`. -/
lemma norm_Ad_hol_frame_le (U : Config N n) (u : Site n → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (Q : Set (Site n)) (B : Form1 N n)
    {ε : ℝ} (hε : 0 ≤ ε) (hB : ∀ μ x, x ∈ Q → x + unit n μ ∈ Q → ‖B μ x‖ ≤ ε)
    (hU : ∀ b : Bond n, b.site ∈ Q ∧ b.plus ∈ Q → U.val b = ((W2 (0 : Form1 N n) B).gauge u).val b)
    (γ : List (Bond n)) (z : Site n) (hγ : Chain z γ) (hγQ : ∀ b ∈ γ, b.site ∈ Q ∧ b.plus ∈ Q) (Z : Mat) :
    ‖Ad (U.hol γ) Z‖ ≤ (1 + 2 * (Real.exp (γ.length * ε) - 1) * Real.exp (γ.length * ε)) * ‖Z‖ := by
  have e1 : U.hol γ = ((W2 (0 : Form1 N n) (restrictQ Q B)).gauge u).hol γ :=
    hol_congr _ _ γ fun b hb => (hU b (hγQ b hb)).trans (val_gauge_restrictQ u Q B b (hγQ b hb))
  rw [e1]
  exact norm_Ad_hol_gauge_le u hu _ (norm_restrictQ_le Q B hε hB) γ z hγ Z

/-- **The transport along one bond of `Q`** changes norms by a factor at most `5` if `ε ≤ 1/2`. -/
lemma norm_Ad_val_frame_le (U : Config N n) (u : Site n → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (Q : Set (Site n)) (B : Form1 N n)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hB : ∀ μ x, x ∈ Q → x + unit n μ ∈ Q → ‖B μ x‖ ≤ ε)
    (hU : ∀ b : Bond n, b.site ∈ Q ∧ b.plus ∈ Q → U.val b = ((W2 (0 : Form1 N n) B).gauge u).val b)
    (b : Bond n) (hb : b.site ∈ Q ∧ b.plus ∈ Q) (Z : Mat) : ‖Ad (U.val b) Z‖ ≤ 5 * ‖Z‖ := by
  have h := norm_Ad_hol_frame_le U u hu Q B hε hB hU [b] b.site ⟨rfl, trivial⟩
    (fun b' hb' => by
      rw [List.mem_singleton] at hb'
      subst hb'
      exact hb) Z
  rw [hol_cons, hol_nil, mul_one] at h
  simp only [List.length_singleton, Nat.cast_one, one_mul] at h
  have he := WalkFamilies.four_exp_sub_le hε hε1
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith

end RetainedUnit

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- **A site within `|·|_∞ ≤ 1` of a site of `{h_□ ≠ 0}`** lies within `3s_j` of the centre. -/
lemma near_of_h_ne {q : Cube S hM hR} {z w : Site (SequenceAverages.N0 S)} (h0 : hWDir S hM hR hD q z ≠ 0)
    (hw : Blocks.dinf w z ≤ 1) : dist (S.ef w) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
  have hzc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hwz : dist (S.ef w) (S.ef z) ≤ SequenceAverages.a0 S := by
    rw [dist_ef_le_dinf]
    have h1 : (Blocks.dinf w z : ℝ) ≤ 1 := by exact_mod_cast hw
    have h2 := (eta_pos (k := S.k) S.Lpos).le
    calc (Blocks.dinf w z : ℝ) * eta S.L S.k ≤ 1 * eta S.L S.k := mul_le_mul_of_nonneg_right h1 h2
      _ = SequenceAverages.a0 S := one_mul _
  have h3 := a0_le_sM (S := S) q.1 hM
  have ha := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have t := dist_triangle (S.ef w) (S.ef z) (cubeC hM hR (q := q))
  linarith

include hme heM in
/-- **Within `3s_j` of the centre the scales of `S` are at most `j + 1`** (those of the local sequence there). -/
lemma sc_le_near {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {z : Site (SequenceAverages.N0 S)}
    (hz : dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) : S.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 := by
  rw [← cubeTR_sc_eq hme heM (inD_of_inDdir S hM hR hD hq) (le_refl m') hz]
  exact cubeTR_sc_le hme heM (inD_of_inDdir S hM hR hD hq) (le_refl m') z

/-- `|z − bc(z)|_∞ ≤ (L^{j(z)} − 1)/2`. -/
lemma dinf_bc_le (z : Site (SequenceAverages.N0 S)) :
    Blocks.dinf z (bc S.toDomSeq z) ≤ Blocks.half S.L (S.toDomSeq.sc z) :=
  Finset.sup_le fun ν _ => Blocks.cd_sub_cen1_le S.L_odd _ (z ν)

/-- `|z − bc(z)|_∞ < L^{j(z)}`. -/
lemma dinf_bc_lt (z : Site (SequenceAverages.N0 S)) :
    Blocks.dinf z (bc S.toDomSeq z) < S.L ^ S.toDomSeq.sc z := by
  have h1 := dinf_bc_le z
  have h2 := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc z)
  omega

include hme heM in
/-- **The block centre of a site within `3s_j` of the centre** lies within `4s_j`. -/
lemma bc_near_cube {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {z : Site (SequenceAverages.N0 S)}
    (hz : dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    dist (S.ef (bc S.toDomSeq z)) (cubeC hM hR (q := q)) ≤ 4 * sM S q.1 := by
  have hsc := sc_le_near hme heM hD hq hz
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hη := (eta_pos (k := S.k) S.Lpos).le
  have h1 : dist (S.ef (bc S.toDomSeq z)) (S.ef z) ≤ sM S q.1 := by
    rw [dist_ef_le_dinf, Blocks.dinf_comm]
    have h2 : (Blocks.dinf z (bc S.toDomSeq z) : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by
      have h3 : Blocks.dinf z (bc S.toDomSeq z) ≤ S.L ^ ((q.1 : ℕ) + 1) :=
        (dinf_bc_lt z).le.trans (Nat.pow_le_pow_right S.Lpos hsc)
      exact_mod_cast h3
    exact (mul_le_mul_of_nonneg_right h2 hη).trans (pow_succ_a0_le q.1 hM)
  have t := dist_triangle (S.ef (bc S.toDomSeq z)) (S.ef z) (cubeC hM hR (q := q))
  linarith

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

include hme heM in
/-- **The pointwise envelopes of `𝔰` near the cube**: if `[𝔰]_{y'} ≤ M` at the points of `𝐁 ∩ □̃⁴`, then at a site
within `3s_j` of the centre `‖p‖ ≤ M` and `‖K‖, ‖ψ‖ ≤ a₀L^{j+1}M` (the block of the site's centre, `divKind_parts`). -/
lemma point_env {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (β : ℝ)
    (U : Config N (SequenceAverages.N0 S))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    {M : ℝ} (hS : ∀ y' : WalkLocal.Bp S, y'.1 ∈ enl q 4 → (divKind β).blk U s y' ≤ M)
    {z : Site (SequenceAverages.N0 S)} (hz : dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    (∀ μ, ‖s.2.2 μ z‖ ≤ M) ∧
      (∀ μ ν, ‖s.1 μ ν z‖ ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * M) ∧
      ‖s.2.1 z‖ ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * M := by
  set y' : WalkLocal.Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩ with hy'def
  have hy' : y'.1 ∈ enl q 4 := by
    have h := bc_near_cube hme heM hD hq hz
    have hs := sM_pos (S := S) q.1
    show dist (S.ef (bc S.toDomSeq z)) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  obtain ⟨hp, hK, hψ, -, -⟩ := divKind_parts β U s y' (hS y' hy')
  have hsc : S.toDomSeq.sc (bc S.toDomSeq z) = S.toDomSeq.sc z := sc_bc S.toDomSeq z
  have hzB : z ∈ blockOf y' := by
    show z ∈ Blk S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq z)) (bc S.toDomSeq z)
    rw [hsc]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hzT : z ∈ blockTilde y' := by
    show Blocks.dinf z (bc S.toDomSeq z) < S.L ^ S.toDomSeq.sc (bc S.toDomSeq z)
    rw [hsc]
    exact dinf_bc_lt z
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hp 0 z hzB)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have haB : WalkLocal.aB S y' ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by
    show (S.L : ℝ) ^ S.toDomSeq.sc (bc S.toDomSeq z) ≤ _
    rw [hsc]
    exact pow_le_pow_right₀ hL1 (sc_le_near hme heM hD hq hz)
  have hc : SequenceAverages.a0 S * WalkLocal.aB S y' * M ≤
      SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haB (SequenceAverages.a0_pos S).le) hM0
  exact ⟨fun μ => hp μ z hzB, fun μ ν => (hK μ ν z hzT).trans hc, (hψ z hzT).trans hc⟩

include hme heM in
/-- **A point of `𝐁` of the reblocked local sequence within `3s_j` of the centre** is a point of `𝐁` of `S` with the same
scale. -/
lemma cubeTR_point {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (y : WalkLocal.Bp (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))
    (hy : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    y.1 ∈ detB S.toDomSeq ∧
      (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1 = S.toDomSeq.sc y.1 := by
  have hsc := cubeTR_sc_eq hme heM (inD_of_inDdir S hM hR hD hq) hm hy
  refine ⟨?_, hsc⟩
  have h1 := (mem_detB_iff_inLat (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) y.1).1 y.2
  rw [hsc] at h1
  exact (mem_detB_iff_inLat S y.1).2 h1

include hme heM in
/-- **A point of `𝐁` of the reblocked local sequence whose cube meets `{h_□ ≠ 0}`** is a point of `𝐁 ∩ □̃⁴` of `S`
with the same scale. -/
lemma cubeTR_meets_point {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (y : WalkLocal.Bp (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))
    (hy : ∃ z, Blocks.dinf z y.1 <
      S.L ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1 ∧
        hWDir S hM hR hD q z ≠ 0) :
    y.1 ∈ detB S.toDomSeq ∧ y.1 ∈ enl q 4 ∧
      (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1 = S.toDomSeq.sc y.1 := by
  obtain ⟨z, hz, h0⟩ := hy
  have hnear := (cube_meets_h_near hme heM hD hq hm y.1 z hz h0).1
  have hs := sM_pos (S := S) q.1
  have h3 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by linarith
  obtain ⟨hyS, hsc⟩ := cubeTR_point hme heM hD hq hm y h3
  refine ⟨hyS, ?_, hsc⟩
  show dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast
  linarith

/-- At such a point the spacing of `S` is that of the local sequence. -/
lemma aB_cubeTR_eq {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (y : WalkLocal.Bp (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))
    (hyS : y.1 ∈ detB S.toDomSeq)
    (hsc : (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1 = S.toDomSeq.sc y.1) :
    WalkLocal.aB S ⟨y.1, hyS⟩ = WalkLocal.aB (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) y := by
  show (S.L : ℝ) ^ S.toDomSeq.sc y.1 =
    (S.L : ℝ) ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1
  rw [hsc]

/-- At such a point the cube of the local sequence is `Δ̃(y)` of `S`. -/
lemma mem_blockTilde_cubeTR {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (y : WalkLocal.Bp (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))
    (hyS : y.1 ∈ detB S.toDomSeq)
    (hsc : (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1 = S.toDomSeq.sc y.1)
    {x : Site (SequenceAverages.N0 S)}
    (hx : Blocks.dinf x y.1 < S.L ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1) :
    x ∈ blockTilde (⟨y.1, hyS⟩ : WalkLocal.Bp S) := by
  show Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1
  rw [← hsc]
  exact hx

/-- **The oscillation of `h_□`**: `|h(x') − h(x)| ≤ (|x − x'|₁/a)^β·K_ha₀a/s_j` for `|x − x'|₁ ≤ a` (`hWDir_lip`,
`|·|_∞ ≤ |·|₁`, `d ≤ a(d/a)^β`). -/
lemma osc_le (q : Cube S hM hR) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) {β : ℝ}
    (hβ1 : β ≤ 1) {x x' : Site (SequenceAverages.N0 S)} (hne : x ≠ x') {a : ℝ} (hdR : (Blocks.d1 x x' : ℝ) ≤ a) :
    |hWDir S hM hR hD q x' - hWDir S hM hR hD q x| ≤
      ((Blocks.d1 x x' : ℝ) / a) ^ β * ((776 * max C 3 * S.L + 3) / sM S q.1 * SequenceAverages.a0 S * a) := by
  have hKh0 : (0 : ℝ) ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hlip : |hWDir S hM hR hD q x' - hWDir S hM hR hD q x| ≤
      (776 * max C 3 * S.L + 3) / sM S q.1 * ((Blocks.dinf x' x : ℝ) * SequenceAverages.a0 S) :=
    hWDir_lip S hM hR hD hC0 hC q x' x
  have hd1 : (Blocks.dinf x' x : ℝ) ≤ Blocks.d1 x x' := by
    rw [Blocks.dinf_comm]
    exact_mod_cast Blocks.dinf_le_d1 x x'
  have hd1pos : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
  have hr := le_mul_rpow_ratio hd1pos hdR hβ1
  have hK' : 0 ≤ (776 * max C 3 * S.L + 3) / sM S q.1 := div_nonneg hKh0 hs.le
  calc |hWDir S hM hR hD q x' - hWDir S hM hR hD q x| ≤
        (776 * max C 3 * S.L + 3) / sM S q.1 * ((Blocks.dinf x' x : ℝ) * SequenceAverages.a0 S) := hlip
    _ ≤ (776 * max C 3 * S.L + 3) / sM S q.1 * ((a * ((Blocks.d1 x x' : ℝ) / a) ^ β) * SequenceAverages.a0 S) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hd1.trans hr) ha0.le) hK'
    _ = _ := by ring

/-- **The total of `holder_cutoff_le`** with the envelopes of the cube: at most `(a₀L^{j+1})³(10 + K_h)M`. -/
lemma total_le {a0 aB L1 s ε Kh M : ℝ} (ha0 : 0 < a0) (haB : 0 < aB) (haBL : aB ≤ L1) (hsmall : L1 * ε ≤ 1 / 2)
    (hε : 0 ≤ ε) (hL1s : L1 * a0 ≤ s) (hs : 0 < s) (hKh : 0 ≤ Kh) (hM : 0 ≤ M) :
    1 * (a0 * aB) ^ (-(-2 : ℝ)) * (a0 * aB * M + (16 * aB * ε * (a0 * aB * M) + a0 * aB * M +
      Kh / s * a0 * aB * (a0 * aB * M))) ≤ (a0 * L1) ^ 3 * (10 + Kh) * M := by
  rw [show (-(-2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hA := mul_pos ha0 haB
  have hAle : a0 * aB ≤ a0 * L1 := mul_le_mul_of_nonneg_left haBL ha0.le
  have hε' : aB * ε ≤ 1 / 2 := (mul_le_mul_of_nonneg_right haBL hε).trans hsmall
  have hAs : a0 * aB ≤ s := hAle.trans (by rw [mul_comm]; exact hL1s)
  have hfac : 2 + 16 * (aB * ε) + Kh / s * (a0 * aB) ≤ 10 + Kh := by
    have h1 : Kh / s * (a0 * aB) ≤ Kh := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs]
      exact mul_le_mul_of_nonneg_left hAs hKh
    linarith
  have hfac0 : 0 ≤ 2 + 16 * (aB * ε) + Kh / s * (a0 * aB) := by
    have h1 : 0 ≤ Kh / s * (a0 * aB) := mul_nonneg (div_nonneg hKh hs.le) hA.le
    have h2 : 0 ≤ aB * ε := mul_nonneg haB.le hε
    linarith
  have h3 : (a0 * aB) ^ 3 ≤ (a0 * L1) ^ 3 := pow_le_pow_left₀ hA.le hAle 3
  calc 1 * (a0 * aB) ^ 2 * (a0 * aB * M + (16 * aB * ε * (a0 * aB * M) + a0 * aB * M +
        Kh / s * a0 * aB * (a0 * aB * M))) = (a0 * aB) ^ 3 * M * (2 + 16 * (aB * ε) + Kh / s * (a0 * aB)) := by
        ring
    _ ≤ (a0 * L1) ^ 3 * M * (10 + Kh) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h3 hM) hfac hfac0
          (mul_nonneg (pow_nonneg (mul_nonneg ha0.le (haB.le.trans haBL)) 3) hM)
    _ = _ := by ring

include hme heM in
/-- **The local Hölder norm of `h_□F` at the frame**, for the reblocked local sequence with the weight `1` and
`σ = −2`: if `F` and its moduli with the transports of `𝐔` are bounded by `a₀a_{y'}M` at the points `y'` of
`𝐁 ∩ □̃⁴`, the norm is at most `(a₀L^{j+1})³(10 + K_h)M` (`holder_cutoff_le` with the frame defect `16a_yε`
(`cube_frame_defect`) and the oscillation `K_ha₀a_y/s_j` of `h_□` (`hWDir_lip`)). -/
lemma cube_holder_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (hLT : 3 < S.L ^ S.mT) (U V : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (B B' : Form1 N (SequenceAverages.N0 S))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B μ x‖ ≤ ε)
    (hB' : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B' μ x‖ ≤ ε)
    (hU : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      U.val b = ((RetainedUnit.W2 (0 : Form1 N _) B).gauge u).val b)
    (hV : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      V.val b = ((RetainedUnit.W2 (0 : Form1 N _) B').gauge u).val b)
    (hsmall : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * ε ≤ 1 / 2)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    {β : ℝ} (hβ1 : β ≤ 1) {ι : Type} [Finite ι] (F : ι → Site (SequenceAverages.N0 S) → Mat) {M : ℝ} (hM0 : 0 ≤ M)
    (hFval : ∀ y' : WalkLocal.Bp S, y'.1 ∈ enl q 4 → ∀ i x, x ∈ blockTilde y' →
      ‖F i x‖ ≤ SequenceAverages.a0 S * WalkLocal.aB S y' * M)
    (hFmod : ∀ y' : WalkLocal.Bp S, y'.1 ∈ enl q 4 → ∀ i x x' (γ : List (Bond (SequenceAverages.N0 S))),
      x ∈ blockTilde y' → x' ∈ blockTilde y' → x ≠ x' → Transports.IsShortest x x' γ →
      ‖Ad (U.hol γ) (F i x') - F i x‖ ≤
        ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y') ^ β * (SequenceAverages.a0 S * WalkLocal.aB S y' * M)) :
    landauLocalHolderNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V (fun _ => 1) β (-2)
      (fun i x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • F i x) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 * (10 + (776 * max C 3 * S.L + 3)) * M := by
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hKh0 : (0 : ℝ) ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have hpos (y : WalkLocal.Bp (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) :=
    WalkLocal.aB_pos (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) y
  have haBT (y : WalkLocal.Bp (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) :
      WalkLocal.aB (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) y ≤
        (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
    pow_le_pow_right₀ hL1 (cubeTR_sc_le hme heM (inD_of_inDdir S hM hR hD hq) hm y.1)
  refine holder_cutoff_le (T := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) U V (fun _ => 1)
    (fun _ => zero_le_one) β (-2) F (hWDir S hM hR hD q)
    (fun x => ((toDomainsDirichlet S hM hR hD).pu_mem q _).1)
    (fun x => ((toDomainsDirichlet S hM hR hD).pu_mem q _).2)
    (fun y => SequenceAverages.a0 S * WalkLocal.aB _ y * M) (fun y => SequenceAverages.a0 S * WalkLocal.aB _ y * M)
    (fun y => 16 * WalkLocal.aB _ y * ε)
    (fun y => (776 * max C 3 * S.L + 3) / sM S q.1 * SequenceAverages.a0 S * WalkLocal.aB _ y)
    (fun y => mul_nonneg (mul_nonneg ha0.le (hpos y).le) hM0) (fun y => mul_nonneg (mul_nonneg ha0.le (hpos y).le) hM0)
    (fun y => mul_nonneg (mul_nonneg (by norm_num) (hpos y).le) hε)
    (fun y => mul_nonneg (mul_nonneg (div_nonneg hKh0 hs.le) ha0.le) (hpos y).le)
    (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg ha0.le (pow_nonneg (by positivity) _)) 3) (by linarith)) hM0)
    ?_ ?_ ?_ ?_ ?_
  · -- values
    intro y i x hy hx
    obtain ⟨hyS, hy4, hsc⟩ := cubeTR_meets_point hme heM hD hq hm y hy
    have h1 := hFval ⟨y.1, hyS⟩ hy4 i x (mem_blockTilde_cubeTR hme heM hD hq hm y hyS hsc hx)
    rwa [aB_cubeTR_eq hme heM hD hq hm y hyS hsc] at h1
  · -- moduli with the transports of `𝐔`
    intro y i x x' γ hy hx hx' hne _ hp
    obtain ⟨hyS, hy4, hsc⟩ := cubeTR_meets_point hme heM hD hq hm y hy
    have h1 := hFmod ⟨y.1, hyS⟩ hy4 i x x' γ (mem_blockTilde_cubeTR hme heM hD hq hm y hyS hsc hx)
      (mem_blockTilde_cubeTR hme heM hD hq hm y hyS hsc hx') hne hp
    rwa [aB_cubeTR_eq hme heM hD hq hm y hyS hsc] at h1
  · -- the frame defect
    rintro y x x' γ ⟨z, hz, h0⟩ hx hx' hne hd hp Z
    exact cube_frame_defect hme heM hD hq hm hLT U V u hu B B' hε hB hB' hU hV hsmall y.1 z hz h0 x x' γ hx hx'
      hne hd hp hβ1 Z
  · -- the oscillation of `h_□`
    intro y x x' _ _ _ hne hd
    have hdR : (Blocks.d1 x x' : ℝ) ≤
        WalkLocal.aB (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) y := by
      show (Blocks.d1 x x' : ℝ) ≤
        (S.L : ℝ) ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1
      exact_mod_cast hd
    exact osc_le hD q hC0 hC hβ1 hne hdR
  · -- the total
    intro y _
    exact total_le ha0 (hpos y) (haBT y) hsmall hε (pow_succ_a0_le (S := S) q.1 hM) hs hKh0 hM0

/-- `|x − x|_∞ ≤ 1`. -/
lemma dinf_self_le_one (x : Site (SequenceAverages.N0 S)) : Blocks.dinf x x ≤ 1 := by
  unfold Blocks.dinf
  exact Finset.sup_le fun κ _ => by
    rw [sub_self, Blocks.cd_zero]
    exact zero_le_one

/-- A site within `3s_j` of the centre lies in `□̃⁵`. -/
lemma mem_enl5_of_near {q : Cube S hM hR} {w : Site (SequenceAverages.N0 S)}
    (hw : dist (S.ef w) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) : w ∈ enl q 5 := by
  have hs := sM_pos (S := S) q.1
  show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast
  linarith

include hme heM in
/-- **One commutator term**: for neighbours `w, w'` (`|w' − w|_∞ ≤ 1`), a transport `g` which changes the values of
`K` and `ψ` near the cube by a factor at most `5`, `‖a₀^{-1}(h(w') − h(w))Ad_gX‖ ≤ 5K_hM`, since a nonzero difference
puts `w` and `w'` within `3s_j` of the centre, where `‖X‖ ≤ a₀L^{j+1}M`, and `|h(w') − h(w)| ≤ K_ha₀/s_j`. -/
lemma diff_term_le {q : Cube S hM hR} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    {M : ℝ} (hM0 : 0 ≤ M) {w w' : Site (SequenceAverages.N0 S)} (hww : Blocks.dinf w' w ≤ 1) (g : GLN) (X : Mat)
    (hg : dist (S.ef w) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 → dist (S.ef w') (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 →
      ‖Ad g X‖ ≤ 5 * (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * M)) :
    ‖((PairConcrete.aC S)⁻¹ * ((hWDir S hM hR hD q w' - hWDir S hM hR hD q w : ℝ) : ℂ)) • Ad g X‖ ≤
      5 * ((776 * max C 3 * S.L + 3) * M) := by
  have hKh0 : (0 : ℝ) ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  by_cases hd : hWDir S hM hR hD q w' - hWDir S hM hR hD q w = 0
  · rw [hd]
    simp only [Complex.ofReal_zero, mul_zero, zero_smul, norm_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg hKh0 hM0)
  have hnear : dist (S.ef w) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 ∧
      dist (S.ef w') (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
    by_cases hw : hWDir S hM hR hD q w = 0
    · have hw' : hWDir S hM hR hD q w' ≠ 0 := fun h => hd (by rw [h, hw, sub_self])
      exact ⟨near_of_h_ne hD hw' (by rw [Blocks.dinf_comm]; exact hww), near_of_h_ne hD hw' (dinf_self_le_one w')⟩
    · exact ⟨near_of_h_ne hD hw (dinf_self_le_one w), near_of_h_ne hD hw hww⟩
  have hY := hg hnear.1 hnear.2
  have hlip : |hWDir S hM hR hD q w' - hWDir S hM hR hD q w| ≤
      (776 * max C 3 * S.L + 3) / sM S q.1 * ((Blocks.dinf w' w : ℝ) * SequenceAverages.a0 S) :=
    hWDir_lip S hM hR hD hC0 hC q w' w
  have hd1 : (Blocks.dinf w' w : ℝ) ≤ 1 := by exact_mod_cast hww
  have hK' : 0 ≤ (776 * max C 3 * S.L + 3) / sM S q.1 := div_nonneg hKh0 hs.le
  have hr : |hWDir S hM hR hD q w' - hWDir S hM hR hD q w| ≤
      (776 * max C 3 * S.L + 3) / sM S q.1 * SequenceAverages.a0 S := by
    refine hlip.trans (mul_le_mul_of_nonneg_left ?_ hK')
    calc (Blocks.dinf w' w : ℝ) * SequenceAverages.a0 S ≤ 1 * SequenceAverages.a0 S :=
          mul_le_mul_of_nonneg_right hd1 ha0.le
      _ = SequenceAverages.a0 S := one_mul _
  have haC : ‖PairConcrete.aC S‖ = SequenceAverages.a0 S := by
    show ‖((SequenceAverages.a0 S : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hcoef : ‖(PairConcrete.aC S)⁻¹ * ((hWDir S hM hR hD q w' - hWDir S hM hR hD q w : ℝ) : ℂ)‖ ≤
      (776 * max C 3 * S.L + 3) / sM S q.1 := by
    rw [norm_mul, norm_inv, haC, Complex.norm_real, Real.norm_eq_abs, inv_mul_le_iff₀ ha0]
    calc |hWDir S hM hR hD q w' - hWDir S hM hR hD q w| ≤
          (776 * max C 3 * S.L + 3) / sM S q.1 * SequenceAverages.a0 S := hr
      _ = _ := mul_comm _ _
  have h2 : (776 * max C 3 * S.L + 3) / sM S q.1 * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S) ≤
      776 * max C 3 * S.L + 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    exact mul_le_mul_of_nonneg_left (pow_succ_a0_le (S := S) q.1 hM) hKh0
  rw [norm_smul]
  calc ‖(PairConcrete.aC S)⁻¹ * ((hWDir S hM hR hD q w' - hWDir S hM hR hD q w : ℝ) : ℂ)‖ * ‖Ad g X‖ ≤
        (776 * max C 3 * S.L + 3) / sM S q.1 *
          (5 * (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * M)) :=
        mul_le_mul hcoef hY (norm_nonneg _) hK'
    _ = 5 * M * ((776 * max C 3 * S.L + 3) / sM S q.1 *
          ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S)) := by ring
    _ ≤ 5 * M * (776 * max C 3 * S.L + 3) := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hM0)
    _ = _ := by ring

include hme heM in
/-- **The commutator terms `c` of `h_□f_𝔰 = f_{𝔰'}`** are at most `25K_hM` at every site, if the transports of `𝐔`
along the bonds of `□̃⁵` change norms by a factor at most `5` and `[𝔰]_{y'} ≤ M` on `𝐁 ∩ □̃⁴`. -/
lemma leibnizC_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (β : ℝ)
    (U : Config N (SequenceAverages.N0 S))
    (hAd : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 → ∀ Z : Mat,
      ‖Ad (U.val b) Z‖ ≤ 5 * ‖Z‖)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    {M : ℝ} (hM0 : 0 ≤ M) (hS : ∀ y' : WalkLocal.Bp S, y'.1 ∈ enl q 4 → (divKind β).blk U s y' ≤ M)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    ‖WalkLocal.leibnizC (PairConcrete.aC S) U (hWDir S hM hR hD q) s.1 s.2.1 μ x‖ ≤
      25 * ((776 * max C 3 * S.L + 3) * M) := by
  have hKh0 : (0 : ℝ) ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have hb0 : 0 ≤ 5 * ((776 * max C 3 * S.L + 3) * M) := mul_nonneg (by norm_num) (mul_nonneg hKh0 hM0)
  -- the terms of `D^*(hK)`
  have hK : ∀ ν, ‖(if ν ≠ μ then
      ((PairConcrete.aC S)⁻¹ * ((hWDir S hM hR hD q (x - unit _ ν) - hWDir S hM hR hD q x : ℝ) : ℂ)) •
        Ad (U.val ⟨x, ν, false⟩) (s.1 ν μ (x - unit _ ν)) else 0)‖ ≤
      5 * ((776 * max C 3 * S.L + 3) * M) := fun ν => by
    split_ifs
    · refine diff_term_le hme heM hD hC0 hC hM0 (dinf_sub_unit x ν) _ _ fun hw hw' => ?_
      refine (hAd ⟨x, ν, false⟩ ⟨mem_enl5_of_near hw, ?_⟩ _).trans ?_
      · show x - unit _ ν ∈ enl q 5
        exact mem_enl5_of_near hw'
      · exact mul_le_mul_of_nonneg_left ((point_env hme heM hD hq β U s hS hw').2.1 ν μ) (by norm_num)
    · rw [norm_zero]
      exact hb0
  -- the term of `D(hψ)`
  have hψ : ‖((PairConcrete.aC S)⁻¹ * ((hWDir S hM hR hD q (x + unit _ μ) - hWDir S hM hR hD q x : ℝ) : ℂ)) •
      Ad (U μ x) (s.2.1 (x + unit _ μ))‖ ≤ 5 * ((776 * max C 3 * S.L + 3) * M) := by
    refine diff_term_le hme heM hD hC0 hC hM0 (dinf_add_unit x μ) _ _ fun hw hw' => ?_
    have hval : U.val ⟨x, μ, true⟩ = U μ x := by simp [Config.val]
    rw [← hval]
    refine (hAd ⟨x, μ, true⟩ ⟨mem_enl5_of_near hw, ?_⟩ _).trans ?_
    · show (if true then x + unit _ μ else x - unit _ μ) ∈ enl q 5
      exact mem_enl5_of_near hw'
    · exact mul_le_mul_of_nonneg_left (point_env hme heM hD hq β U s hS hw').2.2 (by norm_num)
  have hsum : ‖∑ ν, (if ν ≠ μ then
      ((PairConcrete.aC S)⁻¹ * ((hWDir S hM hR hD q (x - unit _ ν) - hWDir S hM hR hD q x : ℝ) : ℂ)) •
        Ad (U.val ⟨x, ν, false⟩) (s.1 ν μ (x - unit _ ν)) else 0)‖ ≤
      4 * (5 * ((776 * max C 3 * S.L + 3) * M)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ν, ‖(if ν ≠ μ then
          ((PairConcrete.aC S)⁻¹ * ((hWDir S hM hR hD q (x - unit _ ν) - hWDir S hM hR hD q x : ℝ) : ℂ)) •
            Ad (U.val ⟨x, ν, false⟩) (s.1 ν μ (x - unit _ ν)) else 0)‖ ≤
          ∑ _ν : Fin 4, 5 * ((776 * max C 3 * S.L + 3) * M) := Finset.sum_le_sum fun ν _ => hK ν
      _ = _ := by simp
  unfold WalkLocal.leibnizC
  calc ‖-(∑ ν, (if ν ≠ μ then
          ((PairConcrete.aC S)⁻¹ * ((hWDir S hM hR hD q (x - unit _ ν) - hWDir S hM hR hD q x : ℝ) : ℂ)) •
            Ad (U.val ⟨x, ν, false⟩) (s.1 ν μ (x - unit _ ν)) else 0)) -
        ((PairConcrete.aC S)⁻¹ * ((hWDir S hM hR hD q (x + unit _ μ) - hWDir S hM hR hD q x : ℝ) : ℂ)) •
          Ad (U μ x) (s.2.1 (x + unit _ μ))‖ ≤
        4 * (5 * ((776 * max C 3 * S.L + 3) * M)) + 5 * ((776 * max C 3 * S.L + 3) * M) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ hψ)
        rw [norm_neg]
        exact hsum
    _ = _ := by ring

include hme heM in
/-- **The value of `h_□p + c` at a site** is at most `(1 + 25K_h)M`. -/
lemma value_point_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (β : ℝ)
    (U : Config N (SequenceAverages.N0 S))
    (hAd : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 → ∀ Z : Mat,
      ‖Ad (U.val b) Z‖ ≤ 5 * ‖Z‖)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    {M : ℝ} (hM0 : 0 ≤ M) (hS : ∀ y' : WalkLocal.Bp S, y'.1 ∈ enl q 4 → (divKind β).blk U s y' ≤ M)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    ‖((fun μ x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.2 μ x) +
      WalkLocal.leibnizC (PairConcrete.aC S) U (hWDir S hM hR hD q) s.1 s.2.1) μ x‖ ≤
      (1 + 25 * (776 * max C 3 * S.L + 3)) * M := by
  have hh : 0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 := (toDomainsDirichlet S hM hR hD).pu_mem q _
  have hp : ‖((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.2 μ x‖ ≤ M := by
    by_cases h0 : hWDir S hM hR hD q x = 0
    · rw [h0, Complex.ofReal_zero, zero_smul, norm_zero]
      exact hM0
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.1]
      have h1 := (point_env hme heM hD hq β U s hS (near_of_h_ne hD h0 (dinf_self_le_one x))).1 μ
      calc hWDir S hM hR hD q x * ‖s.2.2 μ x‖ ≤ 1 * M := mul_le_mul hh.2 h1 (norm_nonneg _) zero_le_one
        _ = M := one_mul M
  have hc := leibnizC_le hme heM hD hq β U hAd s hM0 hS hC0 hC μ x
  refine (norm_add_le _ _).trans ?_
  calc ‖((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.2 μ x‖ +
        ‖WalkLocal.leibnizC (PairConcrete.aC S) U (hWDir S hM hR hD q) s.1 s.2.1 μ x‖ ≤
        M + 25 * ((776 * max C 3 * S.L + 3) * M) := add_le_add hp hc
    _ = _ := by ring

include hme heM in
/-- **The value part of the source norm**: `sup_x a_x³‖h_□p + c‖ ≤ (a₀L^{j+1})³(1 + 25K_h)M` for the reblocked local
sequence with the weight `1` (its scales are at most `j + 1`). -/
lemma cube_value_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m') (β : ℝ)
    (U : Config N (SequenceAverages.N0 S))
    (hAd : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 → ∀ Z : Mat,
      ‖Ad (U.val b) Z‖ ≤ 5 * ‖Z‖)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    {M : ℝ} (hM0 : 0 ≤ M) (hS : ∀ y' : WalkLocal.Bp S, y'.1 ∈ enl q 4 → (divKind β).blk U s y' ≤ M)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) :
    landauValueNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) (fun _ => 1) (-3)
      ((fun μ x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.2 μ x) +
        WalkLocal.leibnizC (PairConcrete.aC S) U (hWDir S hM hR hD q) s.1 s.2.1) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 * (1 + 25 * (776 * max C 3 * S.L + 3)) * M := by
  have hKh0 : (0 : ℝ) ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  apply landauValueNorm_le
  intro μ x
  -- the spacing at `x` is at most `a₀L^{j+1}`
  have hsp : vectorBlockSpacing (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) x ^ (-(-3 : ℝ)) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 := by
    rw [show (-(-3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine pow_le_pow_left₀ (vectorBlockSpacing_pos _ x).le ?_ 3
    show SequenceAverages.a0 S *
        (S.L : ℝ) ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc x ≤ _
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL1 (cubeTR_sc_le hme heM (inD_of_inDdir S hM hR hD hq) hm x)) ha0.le
  have hf := value_point_le hme heM hD hq β U hAd s hM0 hS hC0 hC μ x
  show (1 : ℝ) * _ * _ ≤ _
  rw [one_mul]
  calc _ ≤ (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 * ((1 + 25 * (776 * max C 3 * S.L + 3)) * M) :=
        mul_le_mul hsp hf (norm_nonneg _) (pow_nonneg (mul_nonneg ha0.le (pow_nonneg (by positivity) _)) 3)
    _ = _ := by ring

include hme heM in
/-- **The norm of the source `𝔰'` of the unit** (core l. 10047): for the reblocked local sequence of `□` with the
weight `1` and the transports of the frame `V`, if `𝐔 = (e^{iB})^u` and `V = (e^{iB'})^u` on the bonds of `□̃⁵` with
`u` unitary and `‖B‖, ‖B'‖ ≤ ε`, `L^{j+1}ε ≤ 1/2`, and `[𝔰]_{y'} ≤ M` at the points of `𝐁 ∩ □̃⁴`, then the norm
`eq:divergence-source-norm` of `𝔰' = (h_□K, h_□ψ, h_□p + c)` is at most `(a₀L^{j+1})³(21 + 27K_h)M`,
`K_h = 776·max(C, 3)L + 3` with `C` the Lipschitz constant of the profile. -/
theorem cube_source_norm_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (hLT : 3 < S.L ^ S.mT) (U V : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (B B' : Form1 N (SequenceAverages.N0 S))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B μ x‖ ≤ ε)
    (hB' : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B' μ x‖ ≤ ε)
    (hU : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      U.val b = ((RetainedUnit.W2 (0 : Form1 N _) B).gauge u).val b)
    (hV : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      V.val b = ((RetainedUnit.W2 (0 : Form1 N _) B').gauge u).val b)
    (hsmall : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * ε ≤ 1 / 2)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) {β : ℝ} (hβ1 : β ≤ 1)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    {M : ℝ} (hM0 : 0 ≤ M) (hS : ∀ y' : WalkLocal.Bp S, y'.1 ∈ enl q 4 → (divKind β).blk U s y' ≤ M) :
    retainedDivergenceOperatorSourceNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V
      (fun _ => 1) β (fun μ ν x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.1 μ ν x)
      (fun x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.1 x)
      ((fun μ x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.2 μ x) +
        WalkLocal.leibnizC (PairConcrete.aC S) U (hWDir S hM hR hD q) s.1 s.2.1) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 * (21 + 27 * (776 * max C 3 * S.L + 3)) * M := by
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hε1 : ε ≤ 1 / 2 := le_trans (le_mul_of_one_le_left hε hL1) hsmall
  have hAd : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 → ∀ Z : Mat,
      ‖Ad (U.val b) Z‖ ≤ 5 * ‖Z‖ := fun b hb Z =>
    RetainedUnit.norm_Ad_val_frame_le U u hu (enl q 5) B hε hε1 hB hU b hb Z
  have h1 := cube_holder_le hme heM hD hq hm hLT U V u hu B B' hε hB hB' hU hV hsmall hC0 hC hβ1
    (fun (i : Fin 4 × Fin 4) x => s.1 i.1 i.2 x) hM0
    (fun y' hy' i x hx => (divKind_parts β U s y' (hS y' hy')).2.1 i.1 i.2 x hx)
    (fun y' hy' i x x' γ hx hx' hne hp => (divKind_parts β U s y' (hS y' hy')).2.2.2.1 i.1 i.2 x x' γ hx hx' hne hp)
  have h2 := cube_holder_le hme heM hD hq hm hLT U V u hu B B' hε hB hB' hU hV hsmall hC0 hC hβ1
    (fun (_ : Unit) x => s.2.1 x) hM0
    (fun y' hy' _ x hx => (divKind_parts β U s y' (hS y' hy')).2.2.1 x hx)
    (fun y' hy' _ x x' γ hx hx' hne hp => (divKind_parts β U s y' (hS y' hy')).2.2.2.2 x x' γ hx hx' hne hp)
  have h3 := cube_value_le hme heM hD hq hm β U hAd s hM0 hS hC0 hC
  unfold retainedDivergenceOperatorSourceNorm
  calc _ ≤ (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 * (10 + (776 * max C 3 * S.L + 3)) * M +
        (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 * (10 + (776 * max C 3 * S.L + 3)) * M +
        (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 * (1 + 25 * (776 * max C 3 * S.L + 3)) * M :=
        add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

end WalkFamilies
end CoreLean

end
