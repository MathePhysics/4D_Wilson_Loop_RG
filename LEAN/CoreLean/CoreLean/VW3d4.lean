module

public import CoreLean.VW3d3
public import CoreLean.WideScale

@[expose] public section

/-! # `lem:vertex-walks`, terms (e): the terms `ℒ^{μ,λ}_□`, `ℒ^{0,λ}_□`

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (e) (l. 10195–10199): `ℒ^{0,λ}_□λ = ½k₀` and
`ℒ^{μ,λ}_□λ = ½k_μ` at `(A₂, λ₂) = (0, h_□²λ)`, from fields with their Laplacians (`0`-forms) to sources. At a site
`x` of `Δ(y)`, `y ∈ □̃⁴`, `eq:vertex-weights` holds with `Λ₀ = L²a₀a_yM` (values of `λ` near `y`),
`Λ₁ = 2(1 + c)M` (`dfw_hsq_le`, and `D^*_μ = −Ad·D_μ` one step back), `Λ_A = Λ_{dA} = 0`, and the curvature factor
`a_j^{-2}`; for `ℒ^{0,λ}` also `Λ_R`, the Laplacian of `h_□²λ` at `x`: by `lap_hmul_le` it is `h_□²Δ_𝐔λ` plus the
first differences of `h_□²` (at most `2C_{pu}a₀/s_j`, `hWDir_lip`) times `D_μλ`, `D^*_μλ` and the second differences
(at most `2(C_{pu}a₀/s_j)² + 2C_{sec}L²a₀²/s_j²`, `hWDir_second_sh`) times `λ`, so `Λ_R ≤ C_R(a₀a_y)^{-1}M` with
`a_y‖Δ_𝐔λ‖ ≤ N^Δ_y(λ)`. This gives `p = −2` for `ℒ^{μ,λ}` and `p = −3` for `ℒ^{0,λ}`.
* `hsq_step`, `Csec`, `hsq_second`, `hh_eq_hmul`, `lap_zero_of_local`;
* `L_vals`: values and differences of `h_□²λ` near `x`;
* `L_hyp`: `VWHypL` at `(0, h_□²λ)`;
* `LmuL`, `LmuL_bound`. -/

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

include hD in
/-- **One step of `h_□`**: `|h_□(x') − h_□(x)| ≤ C_{pu}a₀/s_j` for `|x' − x|_∞ ≤ 1`, and the same for `h_□²` with
the factor `2`. -/
lemma hsq_step (q : Cube S hM hR) {x x' : Fine} (h1 : Blocks.dinf x' x ≤ 1) :
    |hWDir S hM hR hD q x' - hWDir S hM hR hD q x| ≤ Cpu S.L * SequenceAverages.a0 S / sM S q.1 ∧
      |hWDir S hM hR hD q x' ^ 2 - hWDir S hM hR hD q x ^ 2| ≤ 2 * (Cpu S.L * SequenceAverages.a0 S / sM S q.1) := by
  have hC := prof_lip.choose_spec
  have hl := hWDir_lip S hM hR hD hC.1 hC.2 q x' x
  have hs : 0 < sM S q.1 := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have h1' : (Blocks.dinf x' x : ℝ) ≤ 1 := by exact_mod_cast h1
  have hfirst : |hWDir S hM hR hD q x' - hWDir S hM hR hD q x| ≤ Cpu S.L * SequenceAverages.a0 S / sM S q.1 := by
    refine hl.trans ?_
    change Cpu S.L / sM S q.1 * ((Blocks.dinf x' x : ℝ) * SequenceAverages.a0 S) ≤ _
    rw [div_mul_eq_mul_div]
    have hCpu : 0 ≤ Cpu S.L := Cpu_nonneg S.L
    apply div_le_div_of_nonneg_right _ hs.le
    exact mul_le_mul_of_nonneg_left (by nlinarith) hCpu
  refine ⟨hfirst, ?_⟩
  have hh := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
  have hh' := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x')
  have e : hWDir S hM hR hD q x' ^ 2 - hWDir S hM hR hD q x ^ 2 =
      (hWDir S hM hR hD q x' - hWDir S hM hR hD q x) * (hWDir S hM hR hD q x' + hWDir S hM hR hD q x) := by ring
  rw [e, abs_mul]
  have h2 : |hWDir S hM hR hD q x' + hWDir S hM hR hD q x| ≤ 2 := by
    rw [abs_le]; constructor <;> [skip; skip] <;>
      simp only [hWDir] <;> linarith [hh.1, hh.2, hh'.1, hh'.2]
  have h0 : 0 ≤ Cpu S.L * SequenceAverages.a0 S / sM S q.1 := by have := Cpu_nonneg S.L; positivity
  calc |hWDir S hM hR hD q x' - hWDir S hM hR hD q x| * |hWDir S hM hR hD q x' + hWDir S hM hR hD q x|
      ≤ (Cpu S.L * SequenceAverages.a0 S / sM S q.1) * 2 := mul_le_mul hfirst h2 (abs_nonneg _) h0
    _ = _ := by ring

/-- The constant of the second differences of the cutoff. -/
def Csec : ℝ := 1000 * prof_second.choose + 6000000 * max prof_lip.choose 3 ^ 2

lemma Csec_nonneg : 0 ≤ Csec := by
  unfold Csec
  have := prof_second.choose_spec.1
  positivity

include hD in
/-- **The second difference of `h_□²` along `±e_μ`**:
`|h²(x + e_μ) + h²(x − e_μ) − 2h²(x)| ≤ 2(C_{pu}a₀/s_j)² + 2C_{sec}L²a₀²/s_j²`, from
`a² + b² − 2c² = (a − c)² + (b − c)² + 2c(a + b − 2c)`. -/
lemma hsq_second (q : Cube S hM hR) {x : Fine} (hxD : S.ef x ∈ ΩD) (μ : Fin 4) :
    |hWDir S hM hR hD q (x + unit _ μ) ^ 2 + hWDir S hM hR hD q (x - unit _ μ) ^ 2 - 2 * hWDir S hM hR hD q x ^ 2| ≤
      2 * (Cpu S.L * SequenceAverages.a0 S / sM S q.1) ^ 2 +
        2 * (Csec * (S.L : ℝ) ^ 2 * SequenceAverages.a0 S ^ 2 / sM S q.1 ^ 2) := by
  have hC1 := prof_lip.choose_spec
  have hC2 := prof_second.choose_spec
  have hsec := hWDir_second_sh hD hC1.1 hC1.2 hC2.1 hC2.2 q hxD true μ false μ
  have e1 : x + sh true μ + sh false μ = x := by simp [sh]
  have e2 : x + sh true μ = x + unit _ μ := by simp [sh]
  have e3 : x + sh false μ = x - unit _ μ := by simp [sh, sub_eq_add_neg]
  rw [e1, e2, e3] at hsec
  have hp := (hsq_step hD q (dinf_add_unit x μ)).1
  have hm := (hsq_step hD q (dinf_sub_unit_le x μ)).1
  have hh := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
  set a := hWDir S hM hR hD q (x + unit _ μ)
  set b := hWDir S hM hR hD q (x - unit _ μ)
  set c := hWDir S hM hR hD q x
  have hc0 : 0 ≤ c := hh.1
  have hc1 : c ≤ 1 := hh.2
  set P := Cpu S.L * SequenceAverages.a0 S / sM S q.1
  set Q := Csec * (S.L : ℝ) ^ 2 * SequenceAverages.a0 S ^ 2 / sM S q.1 ^ 2
  have hQ : |c - a - b + c| ≤ Q := by
    refine hsec.trans (le_of_eq ?_)
    simp only [Q, Csec]
  have e : a ^ 2 + b ^ 2 - 2 * c ^ 2 = (a - c) ^ 2 + (b - c) ^ 2 - 2 * c * (c - a - b + c) := by ring
  rw [e]
  have ha2 : (a - c) ^ 2 ≤ P ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hb2 : (b - c) ^ 2 ≤ P ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have h3 : |2 * c * (c - a - b + c)| ≤ 2 * Q := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_two]
    have := abs_nonneg (c - a - b + c)
    nlinarith
  calc |(a - c) ^ 2 + (b - c) ^ 2 - 2 * c * (c - a - b + c)|
      ≤ |(a - c) ^ 2 + (b - c) ^ 2| + |2 * c * (c - a - b + c)| := abs_sub _ _
    _ ≤ (P ^ 2 + P ^ 2) + 2 * Q := by
        rw [abs_of_nonneg (by positivity)]
        linarith
    _ = _ := by ring

omit [NeZero N] in
lemma hh_eq_hmul (q : Cube S hM hR) (f : Fine → Mat) :
    hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f) = hmul (fun z => hWDir S hM hR hD q z ^ 2) f := by
  funext z
  change ((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • f z) =
    ((hWDir S hM hR hD q z ^ 2 : ℝ) : ℂ) • f z
  rw [smul_smul]
  push_cast
  ring_nf

omit [NeZero N] hD in
/-- **The Laplacian of a function vanishing at `x` and its neighbours** vanishes at `x`. -/
lemma lap_zero_of_local {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (f : Form0 N n) (x : Site n) (h0 : f x = 0)
    (hp : ∀ μ, f (x + unit n μ) = 0) (hm : ∀ μ, f (x - unit n μ) = 0) : Lap a U f x = 0 := by
  simp only [Lap, Dbw, Dfw, sub_add_cancel, h0, hp, hm]
  simp [Ad]

/-- `h_□²λ`. -/
def hhL (q : Cube S hM hR) (l : Fine → Mat) : Fine → Mat :=
  hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q l)

omit hD in
lemma lapField_le (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (l : Fine → Mat) (y : Bp S) :
    retainedBlockNorm U β (.field 1) (fun _ => l) y ≤ (fieldLapKind (N := N) (S := S) β).blk U l y := by
  change _ ≤ retainedBlockNorm U β (.field 1) (fun _ => l) y +
    SequenceAverages.a0 S * aB S y * supSet (fun _ : Unit => Lap (PairConcrete.aC S) U l) (blockOf y : Set Fine)
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le)
    (supSet_nonneg _ _))

omit hD in
lemma lap_le_lapField (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (l : Fine → Mat) (y : Bp S) {x : Fine}
    (hx : x ∈ (blockOf y : Set Fine)) :
    ‖Lap (PairConcrete.aC S) U l x‖ ≤
      (SequenceAverages.a0 S * aB S y)⁻¹ * (fieldLapKind (N := N) (S := S) β).blk U l y := by
  have hvb : 0 < SequenceAverages.a0 S * aB S y := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have h1 := le_supSet (fun _ : Unit => Lap (PairConcrete.aC S) U l) (blockOf y : Set Fine) () hx
  have hN := field_nonneg U β (fun _ : Fin 1 => l) y
  have hb : SequenceAverages.a0 S * aB S y *
      supSet (fun _ : Unit => Lap (PairConcrete.aC S) U l) (blockOf y : Set Fine) ≤
      (fieldLapKind (N := N) (S := S) β).blk U l y := by
    change _ ≤ retainedBlockNorm U β (.field 1) (fun _ => l) y +
      SequenceAverages.a0 S * aB S y * supSet (fun _ : Unit => Lap (PairConcrete.aC S) U l) (blockOf y : Set Fine)
    linarith
  rw [le_inv_mul_iff₀ hvb]
  exact (mul_le_mul_of_nonneg_left h1 hvb.le).trans hb

/-- The constant of the Laplacian of `h_□²λ`. -/
def CR (S : SeqDom) : ℝ :=
  1 + 4 * (10 * Cpu S.L * S.L + (2 * Cpu S.L ^ 2 + 2 * Csec * (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 2)

omit hD in
/-- The arithmetic of the Laplacian bound. -/
lemma lapR_arith {L C Cs M w vb t : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hCs : 0 ≤ Cs) (hM : 0 ≤ M) (hw : 0 ≤ w)
    (hvb : 0 ≤ vb) (hvw : vb * w = 1) (ht0 : 0 ≤ t) (ht : t ≤ L * w) :
    w * M + 4 * (6 * C * t * M + 2 * C * t * (2 * M) + (2 * C ^ 2 + 2 * Cs * L ^ 2) * t ^ 2 * (vb * M)) ≤
      (1 + 4 * (10 * C * L + (2 * C ^ 2 + 2 * Cs * L ^ 2) * L ^ 2)) * w * M := by
  have ht2 : t ^ 2 * vb ≤ L ^ 2 * w := by
    have h1 : t ^ 2 ≤ (L * w) ^ 2 := pow_le_pow_left₀ ht0 ht 2
    calc t ^ 2 * vb ≤ (L * w) ^ 2 * vb := mul_le_mul_of_nonneg_right h1 hvb
      _ = L ^ 2 * w * (vb * w) := by ring
      _ = L ^ 2 * w := by rw [hvw, mul_one]
  have hK : 0 ≤ 2 * C ^ 2 + 2 * Cs * L ^ 2 := by positivity
  have e1 : (2 * C ^ 2 + 2 * Cs * L ^ 2) * t ^ 2 * (vb * M) = (2 * C ^ 2 + 2 * Cs * L ^ 2) * (t ^ 2 * vb) * M := by
    ring
  rw [e1]
  have h3 : (2 * C ^ 2 + 2 * Cs * L ^ 2) * (t ^ 2 * vb) * M ≤ (2 * C ^ 2 + 2 * Cs * L ^ 2) * (L ^ 2 * w) * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 hK) hM
  have h4 : 10 * C * t * M ≤ 10 * C * (L * w) * M := by gcongr
  nlinarith

include hD in
/-- **The values and differences of `h_□²λ` near a site `x` of `Δ(y)`**, `y ∈ □̃⁴`, and its Laplacian at `x`:
`‖h_□²λ‖ ≤ L²a₀a_yM` within `2` of `x`, `‖D_μ(h_□²λ)‖, ‖D^*_μ(h_□²λ)‖ ≤ 2(1 + c)M` near `x`, and
`‖Δ_𝐔(h_□²λ)(x)‖ ≤ C_R(a₀a_y)^{-1}M`, if `N^Δ_{y'}(λ) ≤ M` at the points `y'` of `□̃⁴` with `d(y, y') ≤ 4L(3 + L²)`
and the transports of the links near `x` at most double norms. -/
theorem L_vals (hM3 : 3 ≤ S.mM) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hL4 : 4 ≤ S.L)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
    {β : ℝ} (l : Fine → Mat) {y : Bp S} (hy : y.1 ∈ enl q 4) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (3 + (S.L : ℝ) ^ 2) →
      (fieldLapKind (N := N) (S := S) β).blk U l y' ≤ M)
    {x : Fine} (hx : x ∈ (blockOf y : Set Fine))
    (hT : ∀ μ z (Z : Mat), (near1 x z ∨ near1 x (z + unit _ μ)) →
      ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    (∀ z, Blocks.dinf z x ≤ 2 → ‖hhL hD q l z‖ ≤ (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M) ∧
    (∀ μ z, near1 x z → ‖Dfw (PairConcrete.aC S) U μ (hhL hD q l) z‖ ≤ 2 * (1 + cpuL S) * M ∧
      ‖Dbw (PairConcrete.aC S) U μ (hhL hD q l) z‖ ≤ 2 * (1 + cpuL S) * M) ∧
    ‖Lap (PairConcrete.aC S) U (hhL hD q l) x‖ ≤ CR S * (SequenceAverages.a0 S * aB S y)⁻¹ * M := by
  have hxy : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := blockOf_sub_tilde y hx
  have hpos1 : 1 ≤ S.L ^ S.toDomSeq.sc y.1 := Nat.one_le_pow _ _ S.Lpos
  have hz2 : ∀ z, Blocks.dinf z x ≤ 2 → Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 := fun z hz => by
    have := Blocks.dinf_triangle z x y.1
    omega
  have ha0 := SequenceAverages.a0_pos S
  have hvb0 : 0 < SequenceAverages.a0 S * aB S y := mul_pos ha0 (aB_pos S y)
  have hc0 := cpuL_nonneg S
  have hL : (4 : ℝ) ≤ S.L := by exact_mod_cast hL4
  have hRMs : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (S.L : ℝ) ≤ (S.L : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hR0 : 0 ≤ (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M := by positivity
  have hR1 : 0 ≤ 2 * (1 + cpuL S) * M := by positivity
  have hR2 : 0 ≤ CR S * (SequenceAverages.a0 S * aB S y)⁻¹ * M := by
    unfold CR; have := Cpu_nonneg S.L; have := Csec_nonneg; positivity
  have hval_neg : ∀ μ z, Blocks.dinf z x ≤ 1 →
      Blocks.dinf (z - unit _ μ) x ≤ 2 := fun μ z hz => by
    have := dinf_sub_unit_le z μ
    have := Blocks.dinf_triangle (z - unit _ μ) z x
    omega
  have hval_pos : ∀ μ z, Blocks.dinf z x ≤ 1 →
      Blocks.dinf (z + unit _ μ) x ≤ 2 := fun μ z hz => by
    have := dinf_add_unit z μ
    have := Blocks.dinf_triangle (z + unit _ μ) z x
    omega
  have hzm : ∀ (μ : Fin 4) (z : Fine), U.val ⟨z, μ, false⟩ = (U μ (z - unit _ μ))⁻¹ := fun μ z => by
    simp [Config.val]
  by_cases hnear : ∃ x₀, Blocks.dinf x₀ y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 ∧ hWDir S hM hR hD q x₀ ≠ 0
  · obtain ⟨x₀, hx₀, h0⟩ := hnear
    have hreg := fun z (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) =>
      region3 hD hM3 hRM3 hL4 hq hy hx₀ h0 hz
    have hN : ∀ z, Blocks.dinf z x ≤ 2 → retainedBlockNorm U β (.field 1) (fun _ => l) (bcB S z) ≤ M ∧
        aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y := fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hreg z (hz2 z hz)
      exact ⟨(lapField_le U β l _).trans (hMb _ h1 h2), h3⟩
    have hdf : ∀ μ z, Blocks.dinf z x ≤ 2 →
        ‖Dfw (PairConcrete.aC S) U μ (hhL hD q l) z‖ ≤ (1 + cpuL S) * M := fun μ z hz =>
      (dfw_hsq_le hD hRMs q U β l μ z).trans (mul_le_mul_of_nonneg_left (hN z hz).1 (by
        unfold cpuL at hc0; linarith))
    have hNy : retainedBlockNorm U β (.field 1) (fun _ => l) y ≤ M :=
      (lapField_le U β l y).trans (hMb y hy (by rw [S.dF_self]; positivity))
    refine ⟨fun z hz => ?_, fun μ z hz => ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨h1, h3⟩ := hN z hz
      have hv := val_le_field U β (fun _ : Fin 1 => l) z
      have hl1 : ‖l z‖ ≤ ‖fun _ : Fin 1 => l z‖ := norm_le_pi_norm (fun _ : Fin 1 => l z) 0
      calc ‖hhL hD q l z‖ ≤ ‖l z‖ := norm_hh_le hD q l z
        _ ≤ SequenceAverages.a0 S * aB S (bcB S z) * retainedBlockNorm U β (.field 1) (fun _ => l) (bcB S z) :=
            hl1.trans hv
        _ ≤ SequenceAverages.a0 S * ((S.L : ℝ) ^ 2 * aB S y) * M := by
            have := field_nonneg U β (fun _ : Fin 1 => l) (bcB S z)
            have := (aB_pos S y).le
            gcongr
        _ = _ := by ring
    · have := hdf μ z (by have := near1_dinf hz; omega)
      linarith
    · have hzx := near1_dinf hz
      rw [dbw_eq, norm_neg, hzm μ z]
      have h1 := (hT μ (z - unit _ μ) (Dfw (PairConcrete.aC S) U μ (hhL hD q l) (z - unit _ μ))
        (Or.inr (by rw [sub_add_cancel]; exact hz))).2
      have h2 := hdf μ (z - unit _ μ) (hval_neg μ z hzx)
      linarith
    · -- the Laplacian of `h_□²λ` at `x`
      have hx' : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := hx
      have hbf := blk_field_le U β (fun _ : Fin 1 => l) y hx'
      have hDf : ∀ μ, ‖Dfw (PairConcrete.aC S) U μ l x‖ ≤ M := fun μ => by
        have h := norm_le_pi_norm (fun j : Fin 1 × Fin 4 =>
          Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 ((fun _ => l) j.1) x) ((0 : Fin 1), μ)
        have := mul_nonneg (inv_nonneg.2 hvb0.le) (norm_nonneg (fun _ : Fin 1 => l x))
        exact (h.trans (by linarith)).trans hNy
      have hDb : ∀ μ, ‖Dbw (PairConcrete.aC S) U μ l x‖ ≤ 2 * M := fun μ => by
        rw [dbw_eq, norm_neg, hzm μ x]
        have h1 := (hT μ (x - unit _ μ) (Dfw (PairConcrete.aC S) U μ l (x - unit _ μ))
          (Or.inr (by rw [sub_add_cancel]; exact near1_self x))).2
        have hb2 := blk_field_le U β (fun _ : Fin 1 => l) (bcB S (x - unit _ μ)) (mem_blockOf_bcB _)
        have h := norm_le_pi_norm (fun j : Fin 1 × Fin 4 =>
          Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 ((fun _ => l) j.1) (x - unit _ μ)) ((0 : Fin 1), μ)
        have hv' : 0 ≤ (SequenceAverages.a0 S * aB S (bcB S (x - unit _ μ)))⁻¹ *
            ‖fun _ : Fin 1 => l (x - unit _ μ)‖ :=
          mul_nonneg (inv_nonneg.2 (mul_pos ha0 (aB_pos S _)).le) (norm_nonneg _)
        have h3 := (hN (x - unit _ μ) (by have := dinf_sub_unit_le x μ; omega)).1
        have h4 : ‖Dfw (PairConcrete.aC S) U μ l (x - unit _ μ)‖ ≤ M :=
          (h.trans (by linarith)).trans h3
        linarith
      have hval : ‖l x‖ ≤ SequenceAverages.a0 S * aB S y * M := by
        have hl1 : ‖l x‖ ≤ ‖fun _ : Fin 1 => l x‖ := norm_le_pi_norm (fun _ : Fin 1 => l x) 0
        have h2 : (SequenceAverages.a0 S * aB S y)⁻¹ * ‖fun _ : Fin 1 => l x‖ ≤ M := by
          have := norm_nonneg (fun j : Fin 1 × Fin 4 =>
            Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 ((fun _ => l) j.1) x)
          linarith
        rw [inv_mul_le_iff₀ hvb0] at h2
        linarith
      have hLap0 : ‖Lap (PairConcrete.aC S) U l x‖ ≤ (SequenceAverages.a0 S * aB S y)⁻¹ * M :=
        (lap_le_lapField U β l y hx).trans (mul_le_mul_of_nonneg_left (hMb y hy (by rw [S.dF_self]; positivity))
          (inv_nonneg.2 hvb0.le))
      -- the product rule
      have e : hhL hD q l = hmul (fun z => hWDir S hM hR hD q z ^ 2) l := hh_eq_hmul hD q l
      rw [e]
      have hlap := lap_hmul_le (PairConcrete.aC S) U (fun z => hWDir S hM hR hD q z ^ 2) l x
      have ha : ‖PairConcrete.aC S‖ = SequenceAverages.a0 S := by
        rw [PairConcrete.aC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      rw [ha] at hlap
      have hh := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
      have hh2 : ‖((hWDir S hM hR hD q x ^ 2 : ℝ) : ℂ) • Lap (PairConcrete.aC S) U l x‖ ≤
          (SequenceAverages.a0 S * aB S y)⁻¹ * M := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 : hWDir S hM hR hD q x ^ 2 ≤ 1 := by
          have := hh.2; have := hh.1; simp only [hWDir] at *; nlinarith
        calc hWDir S hM hR hD q x ^ 2 * ‖Lap (PairConcrete.aC S) U l x‖ ≤ 1 * ‖Lap (PairConcrete.aC S) U l x‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact hLap0
      set s := sM S q.1
      have hs : 0 < s := sM_pos (S := S) q.1
      set P := Cpu S.L * SequenceAverages.a0 S / s
      have hterm : ∀ μ : Fin 4,
          (SequenceAverages.a0 S)⁻¹ * |hWDir S hM hR hD q (x + unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2| *
              ‖Dfw (PairConcrete.aC S) U μ l x‖ +
            (SequenceAverages.a0 S)⁻¹ * |hWDir S hM hR hD q (x - unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2| *
              ‖Dbw (PairConcrete.aC S) U μ l x‖ +
            (SequenceAverages.a0 S ^ 2)⁻¹ * |hWDir S hM hR hD q (x + unit _ μ) ^ 2 +
              hWDir S hM hR hD q (x - unit _ μ) ^ 2 - 2 * hWDir S hM hR hD q x ^ 2| * ‖l x‖ ≤
          6 * Cpu S.L * s⁻¹ * M + 2 * Cpu S.L * s⁻¹ * (2 * M) +
            (2 * Cpu S.L ^ 2 + 2 * Csec * (S.L : ℝ) ^ 2) * s⁻¹ ^ 2 *
              (SequenceAverages.a0 S * aB S y * M) := fun μ => by
        have h1 := (hsq_step hD q (dinf_add_unit x μ)).2
        have h2 := (hsq_step hD q (dinf_sub_unit_le x μ)).2
        have hCp := Cpu_nonneg S.L
        have hCs := Csec_nonneg
        have hia : (SequenceAverages.a0 S)⁻¹ * (2 * P) = 2 * Cpu S.L * s⁻¹ := by
          simp only [P]; field_simp
        have hia2 : (SequenceAverages.a0 S ^ 2)⁻¹ * (2 * P ^ 2 +
            2 * (Csec * (S.L : ℝ) ^ 2 * SequenceAverages.a0 S ^ 2 / s ^ 2)) =
            (2 * Cpu S.L ^ 2 + 2 * Csec * (S.L : ℝ) ^ 2) * s⁻¹ ^ 2 := by
          simp only [P]; field_simp
        have hi0 : 0 ≤ (SequenceAverages.a0 S)⁻¹ := inv_nonneg.2 ha0.le
        have hi1 : 0 ≤ (SequenceAverages.a0 S ^ 2)⁻¹ := by positivity
        have t1 : (SequenceAverages.a0 S)⁻¹ * |hWDir S hM hR hD q (x + unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2| *
            ‖Dfw (PairConcrete.aC S) U μ l x‖ ≤ 2 * Cpu S.L * s⁻¹ * M := by
          rw [← hia]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hi0) (hDf μ) (norm_nonneg _) (by positivity)
        have t2 : (SequenceAverages.a0 S)⁻¹ * |hWDir S hM hR hD q (x - unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2| *
            ‖Dbw (PairConcrete.aC S) U μ l x‖ ≤ 2 * Cpu S.L * s⁻¹ * (2 * M) := by
          rw [← hia]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hi0) (hDb μ) (norm_nonneg _) (by positivity)
        have t3 : (SequenceAverages.a0 S ^ 2)⁻¹ * |hWDir S hM hR hD q (x + unit _ μ) ^ 2 +
            hWDir S hM hR hD q (x - unit _ μ) ^ 2 - 2 * hWDir S hM hR hD q x ^ 2| * ‖l x‖ ≤
            (2 * Cpu S.L ^ 2 + 2 * Csec * (S.L : ℝ) ^ 2) * s⁻¹ ^ 2 * (SequenceAverages.a0 S * aB S y * M) +
              4 * Cpu S.L * s⁻¹ * M := by
          by_cases hxD : S.ef x ∈ ΩD
          · have h4 : 0 ≤ 4 * Cpu S.L * s⁻¹ * M := by positivity
            refine le_trans ?_ (le_add_of_nonneg_right h4)
            rw [← hia2]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hsq_second hD q hxD μ) hi1) hval (norm_nonneg _) (by positivity)
          · -- off the domain the scale is `0`, and the first differences suffice
            have h4 : 0 ≤ (2 * Cpu S.L ^ 2 + 2 * Csec * (S.L : ℝ) ^ 2) * s⁻¹ ^ 2 *
                (SequenceAverages.a0 S * aB S y * M) := by positivity
            refine le_trans ?_ (le_add_of_nonneg_left h4)
            have hs0 : aB S y = 1 := by
              unfold aB
              rw [← sc_of_mem_blk S y.2 hx', scale_zero_of_not_mem Fact.out hxD (x := x) (by rw [dinf_self'' S]; omega), pow_zero]
            have h5 : |hWDir S hM hR hD q (x + unit _ μ) ^ 2 + hWDir S hM hR hD q (x - unit _ μ) ^ 2 -
                2 * hWDir S hM hR hD q x ^ 2| ≤ 4 * P := by
              have h6 := abs_add_le (hWDir S hM hR hD q (x + unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2)
                (hWDir S hM hR hD q (x - unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2)
              rw [show hWDir S hM hR hD q (x + unit _ μ) ^ 2 + hWDir S hM hR hD q (x - unit _ μ) ^ 2 -
                2 * hWDir S hM hR hD q x ^ 2 = (hWDir S hM hR hD q (x + unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2) +
                (hWDir S hM hR hD q (x - unit _ μ) ^ 2 - hWDir S hM hR hD q x ^ 2) by ring]
              exact h6.trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
            rw [hs0, mul_one] at hval
            refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 hi1) hval (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
            simp only [P]; field_simp
        linarith
      have hsum := Finset.sum_le_sum fun μ (_ : μ ∈ (Finset.univ : Finset (Fin 4))) => hterm μ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have htot : ‖Lap (PairConcrete.aC S) U (hmul (fun z => hWDir S hM hR hD q z ^ 2) l) x‖ ≤
          (SequenceAverages.a0 S * aB S y)⁻¹ * M + 4 * (6 * Cpu S.L * s⁻¹ * M + 2 * Cpu S.L * s⁻¹ * (2 * M) +
            (2 * Cpu S.L ^ 2 + 2 * Csec * (S.L : ℝ) ^ 2) * s⁻¹ ^ 2 * (SequenceAverages.a0 S * aB S y * M)) := by
        have h0 := norm_sub_norm_le (Lap (PairConcrete.aC S) U (hmul (fun z => hWDir S hM hR hD q z ^ 2) l) x)
          (((hWDir S hM hR hD q x ^ 2 : ℝ) : ℂ) • Lap (PairConcrete.aC S) U l x)
        push_cast at hsum
        have : ((4 : ℕ) : ℝ) = 4 := by norm_num
        linarith
      refine htot.trans ?_
      -- `s_j⁻¹ ≤ L(a₀a_y)⁻¹`
      have haB := aB_le_of_enl4 hD hq hy
      have hst : s⁻¹ ≤ S.L * (SequenceAverages.a0 S * aB S y)⁻¹ := by
        have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
        have h1 : SequenceAverages.a0 S * aB S y ≤ S.L * s := by
          have hvsp : SequenceAverages.a0 S * aB S y ≤ S.L * sp S.L S.k q.1 := by
            rw [sp_eq_a0]
            calc SequenceAverages.a0 S * aB S y
                ≤ SequenceAverages.a0 S * ((S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ)) := mul_le_mul_of_nonneg_left haB ha0.le
              _ = _ := by ring
          have hspS : sp S.L S.k q.1 ≤ s := by
            change sp S.L S.k q.1 ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1
            have : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
            nlinarith
          nlinarith
        rw [inv_le_iff_one_le_mul₀ hs]
        calc (1 : ℝ) = (SequenceAverages.a0 S * aB S y) * (SequenceAverages.a0 S * aB S y)⁻¹ :=
              (mul_inv_cancel₀ hvb0.ne').symm
          _ ≤ (S.L * s) * (SequenceAverages.a0 S * aB S y)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hvb0.le)
          _ = S.L * (SequenceAverages.a0 S * aB S y)⁻¹ * s := by ring
      unfold CR
      have := lapR_arith (L := S.L) (C := Cpu S.L) (Cs := Csec) (M := M) (w := (SequenceAverages.a0 S * aB S y)⁻¹)
        (vb := SequenceAverages.a0 S * aB S y) (t := s⁻¹) (by positivity) (Cpu_nonneg S.L) Csec_nonneg hM0
        (inv_nonneg.2 hvb0.le) hvb0.le (mul_inv_cancel₀ hvb0.ne') (inv_nonneg.2 hs.le) hst
      linarith
  · push_neg at hnear
    have hz0 : ∀ z, Blocks.dinf z x ≤ 2 → hhL hD q l z = 0 := fun z hz =>
      hh_zero hD q l (hnear z (hz2 z hz))
    refine ⟨fun z hz => ?_, fun μ z hz => ⟨?_, ?_⟩, ?_⟩
    · rw [hz0 z hz, norm_zero]; exact hR0
    · have hzx := near1_dinf hz
      have e : Dfw (PairConcrete.aC S) U μ (hhL hD q l) z = 0 := by
        simp only [Dfw, hz0 z (by omega), hz0 _ (hval_pos μ z hzx), sub_zero, smul_zero]
        simp [Ad]
      rw [e, norm_zero]; exact hR1
    · have hzx := near1_dinf hz
      have e : Dbw (PairConcrete.aC S) U μ (hhL hD q l) z = 0 := by
        simp only [Dbw, hz0 z (by omega), hz0 _ (hval_neg μ z hzx), sub_zero, smul_zero]
        simp [Ad]
      rw [e, norm_zero]; exact hR1
    · rw [lap_zero_of_local (PairConcrete.aC S) U _ x (hz0 x (by have := dinf_self_le_one x; omega))
        (fun μ => hz0 _ (by have := dinf_add_unit x μ; omega)) (fun μ => hz0 _ (by have := dinf_sub_unit_le x μ; omega)),
        norm_zero]
      exact hR2

include hD in
/-- **`VWHypL` at `(0, h_□²λ)`** at a site `x` of `Δ(y)`, `y ∈ □̃⁴`: `P = γa_j^{-3}`, `K̄ = Ψ = γa_j^{-2}`,
`Λ₀ = L²a₀a_yM`, `Λ₁ = 2(1 + c)M`, `Λ_R = C_R(a₀a_y)^{-1}M`, `Λ_A = Λ_{dA} = 0`, and the curvature factor of
`site_links_plaq`. -/
theorem L_hyp {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ} (hc : 640 * c ≤ 1) (hM3 : 3 ≤ S.mM)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hL4 : 4 ≤ S.L)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {Φ : Quad S N} (hΦ : Φ ∈ QSmall G c 9 q)
    {β γ : ℝ} (hvx : vxSize q β Φ < γ) (l : Fine → Mat) {y : Bp S} (hy : y.1 ∈ enl q 4) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (3 + (S.L : ℝ) ^ 2) →
      (fieldLapKind (N := N) (S := S) β).blk Φ.U l y' ≤ M)
    {x : Fine} (hx : x ∈ (blockOf y : Set Fine)) :
    VWHypL (PairConcrete.aC S) Φ.U 0 (hhL hD q l) Φ.K Φ.ψ Φ.p x (γ / sp S.L S.k q.1 ^ 3) (γ / sp S.L S.k q.1 ^ 2)
      (γ / sp S.L S.k q.1 ^ 2) 0 ((S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * aB S y) * M)
      (2 * (1 + cpuL S) * M) 0 (CR S * (SequenceAverages.a0 S * aB S y)⁻¹ * M)
      ((‖PairConcrete.aC S‖ ^ 2)⁻¹ * (16 * (1 / 16 * (SequenceAverages.a0 S / sp S.L S.k q.1) ^ 2))) := by
  obtain ⟨hP, hK, hK2, hψ, d4⟩ := vx_site hD hM3 hq hvx hy hx
  obtain ⟨hT, hPl⟩ := site_links_plaq hG hc hΦ x (fun p hp => d4 p (by omega))
  obtain ⟨hv, hd, hlap⟩ := L_vals hD hM3 hRM3 hL4 hq Φ.U l hy hM0 hMb hx hT
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have ha0 := SequenceAverages.a0_pos S
  have hδ : 1 / 16 * (SequenceAverages.a0 S / sp S.L S.k q.1) ^ 2 ≤ 1 / 4 := by
    have h1 : SequenceAverages.a0 S / sp S.L S.k q.1 ≤ 1 := by
      rw [div_le_one hsp, sp_eq_a0]
      have : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by exact_mod_cast S.Lpos)
      nlinarith
    have h0 : 0 ≤ SequenceAverages.a0 S / sp S.L S.k q.1 := by positivity
    nlinarith
  have hx2 : ∀ μ ν, Blocks.dinf (x - unit _ μ - unit _ ν) x ≤ 2 := fun μ ν => by
    have h1 := dinf_sub_unit_le (x - unit _ μ) ν
    have h2 := dinf_sub_unit_le x μ
    have := Blocks.dinf_triangle (x - unit _ μ - unit _ ν) (x - unit _ μ) x
    omega
  have hx2' : ∀ μ ν, Blocks.dinf (x + unit _ μ + unit _ ν) x ≤ 2 := fun μ ν => by
    have h1 := dinf_add_unit (x + unit _ μ) ν
    have h2 := dinf_add_unit x μ
    have := Blocks.dinf_triangle (x + unit _ μ + unit _ ν) (x + unit _ μ) x
    omega
  exact vwhypL_of (PairConcrete.aC S) Φ.U 0 (hhL hD q l) Φ.K Φ.ψ Φ.p x hδ hP hK hK2 hψ
    (fun _ _ _ => by simp) (fun z hz => hv z (by have := near1_dinf hz; omega))
    (fun μ ν => ⟨hv _ (hx2 μ ν), hv _ (hx2' μ ν)⟩) hd (fun _ _ => by simp [Dfw, Dbw, Ad]) hlap hPl hT

/-- **`ℒ^{μ,λ}_□λ = ½k_μ`** at `(A₂, λ₂) = (0, h_□²λ)`. -/
def LmuL (q : Cube S hM hR) (Φ : Quad S N) (l : Fine → Mat) (μ : Fin 4) : Fine → Mat :=
  (1 / 2 : ℂ) • kV (PairConcrete.aC S) Φ.U 0 (hhL hD q l) Φ.K Φ.ψ Φ.p μ

/-- **`ℒ^{0,λ}_□λ = ½k₀`** at `(A₂, λ₂) = (0, h_□²λ)`. -/
def L0L (q : Cube S hM hR) (Φ : Quad S N) (l : Fine → Mat) : Fine → Mat :=
  (1 / 2 : ℂ) • k0V (PairConcrete.aC S) Φ.U 0 (hhL hD q l) Φ.K Φ.ψ Φ.p

/-- The constant of `ℒ^{0,λ}`. -/
def C0L (S : SeqDom) : ℝ :=
  200 * (2 * (S.L : ℝ) ^ 3 * (1 + cpuL S) + 2 * (S.L : ℝ) ^ 2 * CR S + 2 * (S.L : ℝ) ^ 6)

omit [NeZero N] hD in
lemma lmuL_arith {L γ M w vb a P Kb c : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hw : 0 ≤ w) (hvb : 0 ≤ vb)
    (hc : 0 ≤ c) (hvw : vb * w = 1) (hP0 : 0 ≤ P) (hP : P ≤ L ^ 3 * γ * w ^ 3) (hK0 : 0 ≤ Kb)
    (hK : Kb ≤ L ^ 2 * γ * w ^ 2) :
    1 / 2 * (400 * (P * (a * 0 + L ^ 2 * vb * M) + (Kb + Kb) * (0 + 2 * (1 + c) * M))) ≤
      200 * (L ^ 5 + 4 * L ^ 2 * (1 + c)) * γ * w ^ 2 * M := by
  have hX : 0 ≤ L ^ 2 * vb * M := by positivity
  have hY : 0 ≤ 2 * (1 + c) * M := by positivity
  calc 1 / 2 * (400 * (P * (a * 0 + L ^ 2 * vb * M) + (Kb + Kb) * (0 + 2 * (1 + c) * M)))
      = 1 / 2 * (400 * (P * (L ^ 2 * vb * M) + (Kb + Kb) * (2 * (1 + c) * M))) := by ring
    _ ≤ 1 / 2 * (400 * (L ^ 3 * γ * w ^ 3 * (L ^ 2 * vb * M) +
          (L ^ 2 * γ * w ^ 2 + L ^ 2 * γ * w ^ 2) * (2 * (1 + c) * M))) := by gcongr
    _ = 200 * (L ^ 5 + 4 * L ^ 2 * (1 + c)) * γ * w ^ 2 * M := by
        linear_combination (200 * L ^ 5 * γ * M * w ^ 2) * hvw

omit [NeZero N] hD in
lemma l0L_arith {L γ M w vb P Kb c R Φ : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hw : 0 ≤ w) (hvb : 0 ≤ vb)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hvw : vb * w = 1) (hP0 : 0 ≤ P) (hP : P ≤ L ^ 3 * γ * w ^ 3) (hK0 : 0 ≤ Kb)
    (hK : Kb ≤ L ^ 2 * γ * w ^ 2) (hΦ0 : 0 ≤ Φ) (hΦ : Φ ≤ L ^ 2 * w ^ 2) :
    1 / 2 * (400 * (P * (0 + 2 * (1 + c) * M) + (Kb + Kb) * (0 + R * w * M + Φ * (L ^ 2 * vb * M)))) ≤
      200 * (2 * L ^ 3 * (1 + c) + 2 * L ^ 2 * R + 2 * L ^ 6) * γ * w ^ 3 * M := by
  have hX : 0 ≤ L ^ 2 * vb * M := by positivity
  have hY : 0 ≤ 2 * (1 + c) * M := by positivity
  have hZ : 0 ≤ R * w * M := by positivity
  calc 1 / 2 * (400 * (P * (0 + 2 * (1 + c) * M) + (Kb + Kb) * (0 + R * w * M + Φ * (L ^ 2 * vb * M))))
      = 1 / 2 * (400 * (P * (2 * (1 + c) * M) + (Kb + Kb) * (R * w * M + Φ * (L ^ 2 * vb * M)))) := by ring
    _ ≤ 1 / 2 * (400 * (L ^ 3 * γ * w ^ 3 * (2 * (1 + c) * M) +
          (L ^ 2 * γ * w ^ 2 + L ^ 2 * γ * w ^ 2) * (R * w * M + L ^ 2 * w ^ 2 * (L ^ 2 * vb * M)))) := by
        gcongr
    _ = 200 * (2 * L ^ 3 * (1 + c) + 2 * L ^ 2 * R + 2 * L ^ 6) * γ * w ^ 3 * M := by
        linear_combination (400 * L ^ 6 * γ * M * w ^ 3) * hvw

include hD in
/-- **The bound of `ℒ^{μ,λ}_□`**: `‖ℒ^{μ,λ}_□λ‖_{∞,Δ(y)} ≤ 200(L⁵ + 4L²(1 + c))γ(a₀a_y)^{-2}M` for `y ∈ □̃⁴`
(`p = −2`), with `M` bounding `N^Δ_{y'}(λ)` near `y`. -/
theorem LmuL_bound {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ} (hc : 640 * c ≤ 1) (hM3 : 3 ≤ S.mM)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hL4 : 4 ≤ S.L)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {Φ : Quad S N} (hΦ : Φ ∈ QSmall G c 9 q)
    {β γ : ℝ} (hγ : 0 ≤ γ) (hvx : vxSize q β Φ < γ) (l : Fine → Mat) {y : Bp S} (hy : y.1 ∈ enl q 4) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hMb : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (3 + (S.L : ℝ) ^ 2) →
      (fieldLapKind (N := N) (S := S) β).blk Φ.U l y' ≤ M) (μ : Fin 4) :
    (sourceKind (N := N) (S := S)).blk Φ.U (LmuL hD q Φ l μ) y ≤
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
  have h := kV_boundL (L_hyp hD hG hc hM3 hRM3 hL4 hq hΦ hvx l hy hM0 hMb hx) μ
  change ‖(1 / 2 : ℂ) • kV (PairConcrete.aC S) Φ.U 0 (hhL hD q l) Φ.K Φ.ψ Φ.p μ x‖ ≤ _
  rw [norm_smul]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hh]
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
  unfold C0A
  exact lmuL_arith (by positivity) hγ hM0 (inv_nonneg.2 hvb0.le) hvb0.le hc0 (mul_inv_cancel₀ hvb0.ne')
    (by positivity) hs3 (by positivity) hs2

include hD in
/-- **The bound of `ℒ^{0,λ}_□`**: `‖ℒ^{0,λ}_□λ‖_{∞,Δ(y)} ≤ C_{0λ}γ(a₀a_y)^{-3}M` for `y ∈ □̃⁴` (`p = −3`), with `M`
bounding `N^Δ_{y'}(λ)` near `y`. -/
theorem L0L_bound {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ} (hc : 640 * c ≤ 1) (hM3 : 3 ≤ S.mM)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hL4 : 4 ≤ S.L)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {Φ : Quad S N} (hΦ : Φ ∈ QSmall G c 9 q)
    {β γ : ℝ} (hγ : 0 ≤ γ) (hvx : vxSize q β Φ < γ) (l : Fine → Mat) {y : Bp S} (hy : y.1 ∈ enl q 4) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hMb : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (3 + (S.L : ℝ) ^ 2) →
      (fieldLapKind (N := N) (S := S) β).blk Φ.U l y' ≤ M) :
    (sourceKind (N := N) (S := S)).blk Φ.U (L0L hD q Φ l) y ≤
      C0L S * γ * WalkLocal.vectorBlockSpacing S y.1 ^ (-3 : ℤ) * M := by
  have hvbs : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  have ha0 := SequenceAverages.a0_pos S
  have hvb0 : 0 < SequenceAverages.a0 S * aB S y := mul_pos ha0 (aB_pos S y)
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have hc0 := cpuL_nonneg S
  have hCR : 0 ≤ CR S := by unfold CR; have := Cpu_nonneg S.L; have := Csec_nonneg; positivity
  obtain ⟨hs2, hs3⟩ := sp_pow_bounds (aB_le_of_enl4 hD hq hy) hγ
  obtain ⟨hs2', -⟩ := sp_pow_bounds (aB_le_of_enl4 hD hq hy) (zero_le_one)
  rw [hvbs, zpow_neg, zpow_ofNat, ← inv_pow]
  have hB0 : 0 ≤ C0L S * γ * (SequenceAverages.a0 S * aB S y)⁻¹ ^ 3 * M := by unfold C0L; positivity
  refine supSet_le _ _ hB0 fun x hx => (pi_norm_le_iff_of_nonneg hB0).2 fun _ => ?_
  have ha : ‖PairConcrete.aC S‖ = SequenceAverages.a0 S := by
    rw [PairConcrete.aC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  have hΦe : (‖PairConcrete.aC S‖ ^ 2)⁻¹ * (16 * (1 / 16 * (SequenceAverages.a0 S / sp S.L S.k q.1) ^ 2)) =
      1 / sp S.L S.k q.1 ^ 2 := by
    rw [ha]; field_simp
  have hΦ0 : 0 ≤ (‖PairConcrete.aC S‖ ^ 2)⁻¹ * (16 * (1 / 16 * (SequenceAverages.a0 S / sp S.L S.k q.1) ^ 2)) := by
    positivity
  have h := k0V_boundL (L_hyp hD hG hc hM3 hRM3 hL4 hq hΦ hvx l hy hM0 hMb hx) hΦ0
  change ‖(1 / 2 : ℂ) • k0V (PairConcrete.aC S) Φ.U 0 (hhL hD q l) Φ.K Φ.ψ Φ.p x‖ ≤ _
  rw [norm_smul]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hh]
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
  have e : CR S * (SequenceAverages.a0 S * aB S y)⁻¹ * M = CR S * (SequenceAverages.a0 S * aB S y)⁻¹ * M := rfl
  unfold C0L
  refine le_trans (le_of_eq (by ring)) (l0L_arith (R := CR S) (by positivity) hγ hM0 (inv_nonneg.2 hvb0.le) hvb0.le
    hc0 hCR (mul_inv_cancel₀ hvb0.ne') (by positivity) hs3 (by positivity) hs2 hΦ0 ?_)
  rw [hΦe]
  simpa only [mul_one, one_div] using hs2'

end WalkFamilies
end CoreLean

end
