module

public import CoreLean.LocalUnitsSource
public import CoreLean.WalkUnitsL2SDD
public import CoreLean.WalkVecLocalD
public import CoreLean.HolderTelescope

@[expose] public section

/-! # `lem:local-units`(iii): the field norm of `h_□v`

BALABAN_CORE.tex, l. 10051: for `v = G_□f_{𝔰'}` the field `𝒰_□𝔰 = h_□v` has `N_y(h_□v) ≤ C a_j^{-2}·(Green bound)`
at the points `y ∈ 𝐁 ∩ □̃⁴`, by the bounds of `h_□` and of its first and second differences.

The differences `D_𝐔(h_□v) = h_□(· + e_μ)D_Vv + a₀^{-1}(h_□(· + e_μ) − h_□)v` are read at the frame `V` (where
`h_□ ≠ 0` the two configurations agree). In the Hölder quotients of `D(h_□v)` the second term is telescoped bond by
bond along the path (`telescope_le`): on a bond `b` its difference is `∂h_□(b⁺)·(bond difference of v) + (∂h_□(b⁺) −
∂h_□(b⁻))v(b⁻)`, and the second differences of `h_□` are needed only where `v(b⁻) ≠ 0`, that is on the Dirichlet
domain, where `pu_second` bounds them (`lem:partition-of-unity`(ii) gives them at the sites of the Dirichlet domain
only). This file: the second differences of the Dirichlet cutoff (`hWDir_second_sh`), the frame defect for any block
cube near `□` (`frame_defect_gen`), the transports along a path in such a cube (`hol_frame_le_gen`), the bond
differences (`bondDiff_frame_le`), and the identity `D_𝐔(h_□v) = D_V(h_□v)` (`Dfw_hv_frame`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-! ### The second differences of the Dirichlet cutoff on the Dirichlet domain -/

omit hD in
lemma hWDir_sh (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) (x : Site (SequenceAverages.N0 S)) (b : Bool)
    (κ : Fin 4) :
    hWDir S hM hR hD q (x + sh b κ) = (toDomainsDirichlet S hM hR hD).hpu q (WalkBridge.lift S x + vsh S b κ) := by
  obtain ⟨w, hw, he⟩ := lift_sh x b κ
  simp only [hWDir]
  rw [he]
  exact hpu_periodic _ q _ w hw

omit hD in
lemma hWDir_sh2 (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) (x : Site (SequenceAverages.N0 S)) (b : Bool)
    (κ : Fin 4) (b' : Bool) (ν : Fin 4) :
    hWDir S hM hR hD q (x + sh b κ + sh b' ν) =
      (toDomainsDirichlet S hM hR hD).hpu q (WalkBridge.lift S x + vsh S b κ + vsh S b' ν) := by
  obtain ⟨w, hw, he⟩ := lift_sh x b κ
  obtain ⟨w', hw', he'⟩ := lift_sh (x + sh b κ) b' ν
  simp only [hWDir]
  rw [he', he]
  have e : WalkBridge.lift S x + vsh S b κ + w + vsh S b' ν + w' =
      WalkBridge.lift S x + vsh S b κ + vsh S b' ν + (w + w') := by abel
  rw [e]
  refine hpu_periodic _ q _ (w + w') fun μ => ?_
  obtain ⟨m, hm⟩ := hw μ
  obtain ⟨m', hm'⟩ := hw' μ
  refine ⟨m + m', ?_⟩
  show (w + w') μ = ((m + m' : ℤ) : ℝ) * ellT S.L S.mT
  simp only [Pi.add_apply, hm, hm']
  push_cast
  ring

omit hD in
/-- **The mixed second differences of the Dirichlet cutoff at a site of the Dirichlet domain**:
`|h_□(x + s + s') − h_□(x + s) − h_□(x + s') + h_□(x)| ≤ K₂L²a₀²/s_j²` (`pu_second`, which needs `N ≥ 1` near `x`). -/
lemma hWDir_second_sh (hD : GridDirichlet S hM hR ΩD) {C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (q : Cube S hM hR) {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ ΩD) (b : Bool) (κ : Fin 4)
    (b' : Bool) (ν : Fin 4) :
    |hWDir S hM hR hD q (x + sh b κ + sh b' ν) - hWDir S hM hR hD q (x + sh b κ) - hWDir S hM hR hD q (x + sh b' ν) +
        hWDir S hM hR hD q x| ≤
      (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2 * SequenceAverages.a0 S ^ 2 / sM S q.1 ^ 2 := by
  rw [hWDir_sh2 hD q x b κ b' ν, hWDir_sh hD q x b κ, hWDir_sh hD q x b' ν]
  have hx' : WalkBridge.lift S x ∈ (toDomainsDirichlet S hM hR hD).ΩD := by
    show qT (ellT S.L S.mT) (WalkBridge.lift S x) ∈ ΩD
    rwa [qT_lift]
  have h := (toDomainsDirichlet S hM hR hD).pu_second hC10 hC1 hC20 hC2 q hx' (norm_vsh_le (S := S) b κ)
    (norm_vsh_le (S := S) b' ν)
  exact h

/-- The second end of a bond is its first end plus `sh`. -/
lemma plus_eq_sh {n : ℕ} [NeZero n] (b : Bond n) : b.plus = b.site + sh b.pos b.dir := by
  obtain ⟨s, d, p⟩ := b
  cases p <;> simp [Bond.plus, sh, sub_eq_add_neg]

/-- `x + sh true μ = x + e_μ`. -/
lemma add_sh_true {n : ℕ} [NeZero n] (x : Site n) (μ : Fin 4) : x + sh true μ = x + unit n μ := by
  simp [sh]

/-- `|x − y|₁ ≤ 4|x − y|_∞`. -/
lemma d1_le_four_dinf' {n : ℕ} [NeZero n] (x y : Site n) : Blocks.d1 x y ≤ 4 * Blocks.dinf x y := by
  unfold Blocks.d1
  calc ∑ ν, Blocks.cd (x ν - y ν) ≤ ∑ _ν : Fin 4, Blocks.dinf x y :=
        Finset.sum_le_sum fun ν _ => Blocks.cd_le_dinf x y ν
    _ = 4 * Blocks.dinf x y := by simp

/-- **The bonds of a shortest path between two sites of a block cube** `{|· − y|_∞ < L^j}`, `j ≤ k`, lie in it. -/
lemma path_in_cube {j : ℕ} (hjk : j ≤ S.k) (hLT : 10 < S.L ^ S.mT) {x x' y : Site (SequenceAverages.N0 S)}
    {γ : List (Bond (SequenceAverages.N0 S))} (hp : IsShortest x x' γ) (hx : Blocks.dinf x y < S.L ^ j)
    (hx' : Blocks.dinf x' y < S.L ^ j) :
    ∀ b ∈ γ, Blocks.dinf b.site y ≤ S.L ^ j - 1 ∧ Blocks.dinf b.plus y ≤ S.L ^ j - 1 := by
  have hLpos : 0 < S.L ^ j := pow_pos S.Lpos _
  have h1 := d1_le_four_dinf' x x'
  have h2 := Blocks.dinf_triangle x y x'
  rw [Blocks.dinf_comm y x'] at h2
  have hn : 2 * (2 * (S.L ^ j - 1) + Blocks.d1 x x') < SequenceAverages.N0 S := by
    have h3 : S.L ^ j ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos hjk
    have h4 : 10 * S.L ^ S.k < S.L ^ S.mT * S.L ^ S.k := Nat.mul_lt_mul_of_pos_right hLT (pow_pos S.Lpos _)
    rw [← pow_add] at h4
    have h5 : 2 * (2 * (S.L ^ j - 1) + Blocks.d1 x x') < 2 * S.L ^ (S.mT + S.k) := by omega
    exact lt_of_lt_of_eq h5 (SequenceAverages.N0_eq S).symm
  exact Transports.shortest_in_cube hp (r := S.L ^ j - 1) (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hx') hn

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The frame defect at a block cube near `□`**: if the cube `{|· − y|_∞ < L^j}`, `j ≤ j(□) + 1`, lies in `□̃⁵`, then
along a shortest path between two of its sites with `|x − x'|₁ ≤ L^j`,
`‖Ad_{V(γ)}Z − Ad_{𝐔(γ)}Z‖ ≤ (|x − x'|₁/L^j)^β·16L^jε‖Z‖` (as `cube_frame_defect`). -/
lemma frame_defect_gen {q : Cube S hM hR} (hLT : 10 < S.L ^ S.mT) (U V : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (B B' : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B μ x‖ ≤ ε)
    (hB' : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B' μ x‖ ≤ ε)
    (hU : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      U.val b = ((RetainedUnit.W2 (0 : Form1 N _) B).gauge u).val b)
    (hV : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      V.val b = ((RetainedUnit.W2 (0 : Form1 N _) B').gauge u).val b)
    (hsmall : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * ε ≤ 1 / 2) {j : ℕ} (hjq : j ≤ (q.1 : ℕ) + 1) (hjk : j ≤ S.k)
    (y : Site (SequenceAverages.N0 S)) (hcube : ∀ w, Blocks.dinf w y ≤ S.L ^ j - 1 → w ∈ enl q 5)
    (x x' : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S)))
    (hx : Blocks.dinf x y < S.L ^ j) (hx' : Blocks.dinf x' y < S.L ^ j) (hne : x ≠ x')
    (hd : Blocks.d1 x x' ≤ S.L ^ j) (hp : IsShortest x x' γ) {β : ℝ} (hβ1 : β ≤ 1) (Z : Mat) :
    ‖Ad (V.hol γ) Z - Ad (U.hol γ) Z‖ ≤
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β * (16 * (S.L : ℝ) ^ j * ε) * ‖Z‖ := by
  have hball := path_in_cube hjk hLT hp hx hx'
  have hγQ : ∀ b ∈ γ, b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 := fun b hb =>
    ⟨hcube _ (hball b hb).1, hcube _ (hball b hb).2⟩
  have hfr := RetainedUnit.norm_Ad_hol_frame_sub U V u hu (enl q 5) B B' hε hB hB' hU hV γ x
    (CoreLean.SFBounds.chain_of_isPath γ x hp.1) hγQ Z
  rw [norm_sub_rev]
  have hlen : (γ.length : ℝ) = Blocks.d1 x x' := by exact_mod_cast hp.2.2
  rw [hlen] at hfr
  have hd1pos : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
  have hdR : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hd
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ht : (Blocks.d1 x x' : ℝ) * ε ≤ 1 / 2 := by
    have : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL1 hjq
    calc (Blocks.d1 x x' : ℝ) * ε ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * ε :=
          mul_le_mul_of_nonneg_right (hdR.trans this) hε
      _ ≤ 1 / 2 := hsmall
  have he := four_exp_sub_le (mul_nonneg hd1pos.le hε) ht
  have hr := le_mul_rpow_ratio hd1pos hdR hβ1
  calc _ ≤ 4 * (Real.exp ((Blocks.d1 x x' : ℝ) * ε) - 1) * Real.exp ((Blocks.d1 x x' : ℝ) * ε) * ‖Z‖ := hfr
    _ ≤ 16 * ((Blocks.d1 x x' : ℝ) * ε) * ‖Z‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ 16 * ((S.L : ℝ) ^ j * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β * ε) * ‖Z‖ := by
        gcongr
    _ = _ := by ring

/-- **The transports along a shortest path in a block cube near `□`** change norms by at most
`1 + 2(e^{|x − x'|₁ε} − 1)e^{|x − x'|₁ε}`. -/
lemma hol_frame_le_gen {q : Cube S hM hR} (hLT : 10 < S.L ^ S.mT) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (B : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B μ x‖ ≤ ε)
    (hU : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      U.val b = ((RetainedUnit.W2 (0 : Form1 N _) B).gauge u).val b)
    {j : ℕ} (hjk : j ≤ S.k) (y : Site (SequenceAverages.N0 S))
    (hcube : ∀ w, Blocks.dinf w y ≤ S.L ^ j - 1 → w ∈ enl q 5)
    {x x' : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))}
    (hx : Blocks.dinf x y < S.L ^ j) (hx' : Blocks.dinf x' y < S.L ^ j) (hp : IsShortest x x' γ) (Z : Mat) :
    ‖Ad (U.hol γ) Z‖ ≤ (1 + 2 * (Real.exp ((Blocks.d1 x x' : ℝ) * ε) - 1) *
      Real.exp ((Blocks.d1 x x' : ℝ) * ε)) * ‖Z‖ := by
  have hball := path_in_cube hjk hLT hp hx hx'
  have hγQ : ∀ b ∈ γ, b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 := fun b hb =>
    ⟨hcube _ (hball b hb).1, hcube _ (hball b hb).2⟩
  have h := RetainedUnit.norm_Ad_hol_frame_le U u hu (enl q 5) B hε hB hU γ x
    (CoreLean.SFBounds.chain_of_isPath γ x hp.1) hγQ Z
  have hlen : (γ.length : ℝ) = Blocks.d1 x x' := by exact_mod_cast hp.2.2
  rwa [hlen] at h

/-- **The difference along a bond of `□̃⁵`** of a site function `w`: forward, `a₀D_{V,μ}w(b⁻)`; backward,
`−Ad_{V(b)}a₀D_{V,μ}w(b⁺)`; so at most `5a₀A₂` if the differences at both ends are at most `A₂`. -/
lemma bondDiff_frame_le {q : Cube S hM hR} (V : Config N (SequenceAverages.N0 S))
    (hAdV : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 → ∀ Z : Mat,
      ‖Ad (V.val b) Z‖ ≤ 5 * ‖Z‖)
    (w : Site (SequenceAverages.N0 S) → Mat) (b : Bond (SequenceAverages.N0 S))
    (hb : b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5) {A₂ : ℝ}
    (hDw : ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V b.dir w b.site‖ ≤ A₂)
    (hDw' : ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V b.dir w b.plus‖ ≤ A₂) :
    ‖bondDiff V w b‖ ≤ 5 * (SequenceAverages.a0 S * A₂) := by
  have ha0 := SequenceAverages.a0_pos S
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  have hA0 : 0 ≤ A₂ := (norm_nonneg _).trans hDw
  have hnorm (X : Mat) : ‖((SequenceAverages.a0 S : ℝ) : ℂ) • X‖ = SequenceAverages.a0 S * ‖X‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  obtain ⟨z, μ, p⟩ := b
  cases p
  · -- backward bond: `b⁺ = z − e_μ`
    have e : bondDiff V w ⟨z, μ, false⟩ =
        -Ad (V.val ⟨z, μ, false⟩) (((SequenceAverages.a0 S : ℝ) : ℂ) •
          Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ w (z - unit _ μ)) := by
      simp only [bondDiff, Dfw, Bond.plus, Bool.false_eq_true, ↓reduceIte, Config.val, smul_smul,
        mul_inv_cancel₀ ha, one_smul, sub_add_cancel, Ad_sub, ← Ad_mul, inv_mul_cancel, Ad_one]
      abel
    rw [e, norm_neg]
    have h1 := hAdV ⟨z, μ, false⟩ hb (((SequenceAverages.a0 S : ℝ) : ℂ) •
      Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ w (z - unit _ μ))
    rw [hnorm] at h1
    have h2 : ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ w (z - unit _ μ)‖ ≤ A₂ := by
      have := hDw'
      simpa [Bond.plus] using this
    calc _ ≤ 5 * (SequenceAverages.a0 S * ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ w (z - unit _ μ)‖) := h1
      _ ≤ 5 * (SequenceAverages.a0 S * A₂) := by gcongr
  · -- forward bond
    have e : bondDiff V w ⟨z, μ, true⟩ =
        ((SequenceAverages.a0 S : ℝ) : ℂ) • Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ w z := by
      simp only [bondDiff, Dfw, Bond.plus, ↓reduceIte, Config.val, smul_smul, mul_inv_cancel₀ ha, one_smul]
    rw [e, hnorm]
    have h2 : ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ w z‖ ≤ A₂ := hDw
    calc SequenceAverages.a0 S * ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ w z‖ ≤ 1 * (SequenceAverages.a0 S * A₂) := by
          rw [one_mul]; gcongr
      _ ≤ 5 * (SequenceAverages.a0 S * A₂) := by
          have := mul_nonneg ha0.le hA0
          gcongr
          norm_num

/-- **`D_𝐔(h_□v)` at the frame**: if `𝐔` and `V` agree on the bond `(z, μ)` whenever `h_□` and `w` do not both vanish
at `z` and `z + e_μ`, then `D_{𝐔,μ}(h_□w)(z) = h_□(z + e_μ)D_{V,μ}w(z) + a₀^{-1}(h_□(z + e_μ) − h_□(z))w(z)`. -/
lemma Dfw_hv_frame (U V : Config N (SequenceAverages.N0 S)) (h : Site (SequenceAverages.N0 S) → ℝ)
    (w : Site (SequenceAverages.N0 S) → Mat) (μ : Fin 4) (z : Site (SequenceAverages.N0 S))
    (hUV : h z ≠ 0 ∨ h (z + unit _ μ) ≠ 0 → w z ≠ 0 ∨ w (z + unit _ μ) ≠ 0 → U μ z = V μ z) :
    Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ (fun x => ((h x : ℝ) : ℂ) • w x) z =
      ((h (z + unit _ μ) : ℝ) : ℂ) • Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ w z +
        (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (((h (z + unit _ μ) - h z : ℝ) : ℂ) • w z) := by
  by_cases hz : h z = 0 ∧ h (z + unit _ μ) = 0
  · simp only [Dfw, hz.1, hz.2, Complex.ofReal_zero, zero_smul, sub_zero, smul_zero, add_zero]
    simp [Ad]
  · by_cases hw : w z = 0 ∧ w (z + unit _ μ) = 0
    · simp [Dfw, hw.1, hw.2, Ad]
    · have hUV' : U μ z = V μ z := hUV (by tauto) (by tauto)
      have e : Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ (fun x => ((h x : ℝ) : ℂ) • w x) z =
          Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (hmul h w) z := by
        simp only [Dfw, hUV', hmul]
      rw [e, Dfw_hmul]

omit [NeZero N] in
/-- A component of a form which vanishes off `D` is nonzero at a site of `D` only. -/
lemma dset_of_ne {v : Form1 N (SequenceAverages.N0 S)} {D : Set (Site (SequenceAverages.N0 S))}
    (hv0 : ∀ i z, z ∉ D → v i z = 0) {i : Fin 4} {z z' : Site (SequenceAverages.N0 S)}
    (h : v i z ≠ 0 ∨ v i z' ≠ 0) : z ∈ D ∨ z' ∈ D :=
  h.imp (fun h1 => by_contra fun hz => h1 (hv0 i z hz)) (fun h1 => by_contra fun hz => h1 (hv0 i z' hz))

/-! ### The block cubes which meet the support of `h_□` -/

omit [NeZero N] in
include hme heM in
/-- **A block cube `{|· − y|_∞ < a_{j(y)}}` which contains a site within `|·|_∞ ≤ 1` of `{h_□ ≠ 0}`** belongs to a point
`y` within `(7/4)s_j` of the centre, of the scale `j − 1`, `j`, or `j + 1` (`near_scale`: the scales of `y` and of a
site of its cube differ by at most one). -/
lemma near_of_cube_meets {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (y : WalkLocal.Bp S)
    {w : Site (SequenceAverages.N0 S)} (hw : Blocks.dinf w y.1 < S.L ^ S.toDomSeq.sc y.1)
    {w0 : Site (SequenceAverages.N0 S)} (h0 : hWDir S hM hR hD q w0 ≠ 0) (hw0 : Blocks.dinf w w0 ≤ 1) :
    dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 7 / 4 * sM S q.1 ∧ S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 ∧
      (q.1 : ℕ) ≤ S.toDomSeq.sc y.1 + 1 := by
  have hs := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have h12 := a0_le_sM (S := S) q.1 hM
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  -- the site `w` is within `(2/3)s_j + a₀` of the centre
  have hw0c := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hww0 : dist (S.ef w) (S.ef w0) ≤ SequenceAverages.a0 S := by
    rw [dist_ef_le_dinf]
    have h1 : (Blocks.dinf w w0 : ℝ) ≤ 1 := by exact_mod_cast hw0
    calc (Blocks.dinf w w0 : ℝ) * eta S.L S.k ≤ 1 * eta S.L S.k :=
          mul_le_mul_of_nonneg_right h1 (eta_pos (k := S.k) S.Lpos).le
      _ = SequenceAverages.a0 S := one_mul _
  have hwc34 : dist (S.ef w) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1 := by
    have t := dist_triangle (S.ef w) (S.ef w0) (cubeC hM hR (q := q))
    linarith
  have hwc : dist (S.ef w) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by linarith
  have hscw := sc_le_near hme heM hD hq hwc
  -- the scales of `y` and `w` differ by at most one
  have hRM : ((S.toDomSeq).L : ℝ) ≤ (S.toDomSeq).RM := by
    show (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    have h1 : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ S.Lpos
    have h2 : S.L ≤ S.R * S.L ^ S.mM := by nlinarith
    exact_mod_cast h2
  have hns := (S.toDomSeq).near_scale hRM hw
  have hscy2 : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 2 := by omega
  -- `a_{j+2} ≤ s_j`, since `M_w ≥ L²`
  have hmM : 2 ≤ S.mM := by omega
  have hsp : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) := rfl
  have hLL : (S.L : ℝ) ^ ((q.1 : ℕ) + 2) * SequenceAverages.a0 S ≤ sM S q.1 := by
    rw [hsp]
    have h1 : (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_right₀ hL1 hmM
    calc (S.L : ℝ) ^ ((q.1 : ℕ) + 2) * SequenceAverages.a0 S =
          (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hyw : dist (S.ef y.1) (S.ef w) ≤ sM S q.1 := by
    rw [dist_ef_le_dinf, Blocks.dinf_comm]
    have h1 : (Blocks.dinf w y.1 : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by
      have : Blocks.dinf w y.1 ≤ S.L ^ ((q.1 : ℕ) + 2) :=
        hw.le.trans (Nat.pow_le_pow_right S.Lpos hscy2)
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_right h1 (eta_pos (k := S.k) S.Lpos).le).trans hLL
  have hyc : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 7 / 4 * sM S q.1 := by
    have t := dist_triangle (S.ef y.1) (S.ef w) (cubeC hM hR (q := q))
    linarith
  refine ⟨hyc, sc_le_near hme heM hD hq (by linarith), ?_⟩
  exact sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) (by linarith)

omit [NeZero N] in
/-- **The cube of a point within `(7/4)s_j` of the centre, of a scale at most `j + 1`**, lies within `(11/4)s_j`. -/
lemma cube_near {q : Cube S hM hR} (y : Site (SequenceAverages.N0 S))
    (hy : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 7 / 4 * sM S q.1) {j : ℕ} (hj : j ≤ (q.1 : ℕ) + 1)
    {w : Site (SequenceAverages.N0 S)} (hw : Blocks.dinf w y ≤ S.L ^ j) :
    dist (S.ef w) (cubeC hM hR (q := q)) ≤ 11 / 4 * sM S q.1 := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h1 : dist (S.ef w) (S.ef y) ≤ sM S q.1 := by
    rw [dist_ef_le_dinf]
    have h2 : (Blocks.dinf w y : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by
      have : Blocks.dinf w y ≤ S.L ^ ((q.1 : ℕ) + 1) := hw.trans (Nat.pow_le_pow_right S.Lpos hj)
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_right h2 (eta_pos (k := S.k) S.Lpos).le).trans (pow_succ_a0_le q.1 hM)
  have t := dist_triangle (S.ef w) (S.ef y) (cubeC hM hR (q := q))
  linarith

omit [NeZero N] in
/-- Within `(11/4)s_j`: the site is in `□̃⁵` and within `3s_j`. -/
lemma mem_enl5_of_le {q : Cube S hM hR} {w : Site (SequenceAverages.N0 S)}
    (hw : dist (S.ef w) (cubeC hM hR (q := q)) ≤ 11 / 4 * sM S q.1) : w ∈ enl q 5 :=
  mem_enl5_of_near (by have := sM_pos (S := S) q.1; linarith)

include hme heM in
/-- **The pointwise bound of `D_𝐔(h_□v)`**: `‖D_{𝐔,μ}(h_□v_i)(z)‖ ≤ (1 + K_h)A₂`, if near the cube `‖v‖ ≤ a₀L^{j−1}A₂`
and `‖D_Vv‖ ≤ A₂`; it vanishes where `h_□` vanishes at `z` and `z + e_μ`. -/
lemma E_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (U V : Config N (SequenceAverages.N0 S))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (v : Form1 N (SequenceAverages.N0 S)) (Dset : Set (Site (SequenceAverages.N0 S)))
    (hv0 : ∀ i z, z ∉ Dset → v i z = 0) {A₂ : ℝ} (hA₂ : 0 ≤ A₂)
    (hUV : ∀ μ z, z ∈ Dset ∨ z + unit _ μ ∈ Dset → U μ z = V μ z)
    (hval : ∀ i z, dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 →
      ‖v i z‖ ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) * A₂)
    (hDsup : ∀ μ i z, dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 →
      ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) z‖ ≤ A₂)
    (μ i : Fin 4) (z : Site (SequenceAverages.N0 S)) :
    ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ (fun x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x) z‖ ≤
      (1 + (776 * max C 3 * S.L + 3)) * A₂ := by
  have hKh0 : (0 : ℝ) ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  rw [Dfw_hv_frame U V (hWDir S hM hR hD q) (v i) μ z (fun _ hw => hUV μ z (dset_of_ne hv0 hw))]
  by_cases hz : hWDir S hM hR hD q z = 0 ∧ hWDir S hM hR hD q (z + unit _ μ) = 0
  · rw [hz.1, hz.2]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, smul_zero, add_zero, norm_zero]
    exact mul_nonneg (by linarith) hA₂
  have hnear : dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
    by_cases h0 : hWDir S hM hR hD q z = 0
    · have h1 : hWDir S hM hR hD q (z + unit _ μ) ≠ 0 := fun h => hz ⟨h0, h⟩
      refine near_of_h_ne hD h1 ?_
      rw [Blocks.dinf_comm]
      exact dinf_add_unit z μ
    · exact near_of_h_ne hD h0 (dinf_self_le_one z)
  have hh : 0 ≤ hWDir S hM hR hD q (z + unit _ μ) ∧ hWDir S hM hR hD q (z + unit _ μ) ≤ 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q _
  have hlip : |hWDir S hM hR hD q (z + unit _ μ) - hWDir S hM hR hD q z| ≤
      (776 * max C 3 * S.L + 3) / sM S q.1 * SequenceAverages.a0 S := by
    refine (hWDir_lip S hM hR hD hC0 hC q (z + unit _ μ) z).trans (mul_le_mul_of_nonneg_left ?_
      (div_nonneg hKh0 hs.le))
    have h1 : (Blocks.dinf (z + unit _ μ) z : ℝ) ≤ 1 := by exact_mod_cast dinf_add_unit z μ
    calc (Blocks.dinf (z + unit _ μ) z : ℝ) * SequenceAverages.a0 S ≤ 1 * SequenceAverages.a0 S :=
          mul_le_mul_of_nonneg_right h1 ha0.le
      _ = _ := one_mul _
  have hā : SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) ≤ sM S q.1 := by
    have h1 : (S.L : ℝ) ^ ((q.1 : ℕ) - 1) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL1 (by omega)
    have := pow_succ_a0_le (S := S) q.1 hM
    nlinarith
  have h1 : ‖((hWDir S hM hR hD q (z + unit _ μ) : ℝ) : ℂ) • Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) z‖ ≤
      A₂ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.1]
    calc hWDir S hM hR hD q (z + unit _ μ) * ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) z‖ ≤ 1 * A₂ :=
          mul_le_mul hh.2 (hDsup μ i z hnear) (norm_nonneg _) zero_le_one
      _ = A₂ := one_mul _
  have h2 : ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ •
      (((hWDir S hM hR hD q (z + unit _ μ) - hWDir S hM hR hD q z : ℝ) : ℂ) • v i z)‖ ≤
      (776 * max C 3 * S.L + 3) * A₂ := by
    rw [norm_smul, norm_smul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha0.le,
      Real.norm_eq_abs]
    have hv := hval i z hnear
    calc (SequenceAverages.a0 S)⁻¹ * (|hWDir S hM hR hD q (z + unit _ μ) - hWDir S hM hR hD q z| * ‖v i z‖) ≤
          (SequenceAverages.a0 S)⁻¹ * ((776 * max C 3 * S.L + 3) / sM S q.1 * SequenceAverages.a0 S *
            (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) * A₂)) := by
          gcongr
      _ = (776 * max C 3 * S.L + 3) * A₂ * (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) / sM S q.1) := by
          field_simp
      _ ≤ (776 * max C 3 * S.L + 3) * A₂ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hs).2 hā) (mul_nonneg hKh0 hA₂)
      _ = _ := mul_one _
  calc _ ≤ A₂ + (776 * max C 3 * S.L + 3) * A₂ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

/-! ### The telescoped term `(∂_μh_□)v` -/

/-- **The term `(∂_μh_□)v` along a short path in a block cube near `□`**: with `g(z) = h_□(z + e_μ) − h_□(z)`,
`‖Ad_{V(γ)}(g v_i)(x') − (g v_i)(x)‖ ≤ 5|x − x'|₁·(a₀²A₂/s_j)(5K_h + K₂L²)`. On each bond `b` of `γ` the difference is
`g(b⁺)·(bond difference of v_i) + (g(b⁺) − g(b⁻))v_i(b⁻)`; the first factor is at most `K_ha₀/s_j`, the bond difference
at most `5a₀A₂` (`bondDiff_frame_le`), and the second term vanishes unless `b⁻` lies in the Dirichlet domain, where the
second difference of `h_□` is at most `K₂L²a₀²/s_j²` (`hWDir_second_sh`); the initial segments of `γ` change norms by
a factor at most `5` (`telescope_le`). -/
lemma tele_gv_le {q : Cube S hM hR} (hLT : 10 < S.L ^ S.mT) (V : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (B' : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε)
    (hB' : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B' μ x‖ ≤ ε)
    (hV : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      V.val b = ((RetainedUnit.W2 (0 : Form1 N _) B').gauge u).val b)
    (hsmall : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * ε ≤ 1 / 2)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (v : Form1 N (SequenceAverages.N0 S)) (Dset : Set (Site (SequenceAverages.N0 S)))
    (hDset : ∀ z ∈ Dset, S.ef z ∈ ΩD) (hv0 : ∀ i z, z ∉ Dset → v i z = 0) {A₂ : ℝ} (hA₂ : 0 ≤ A₂)
    (hval : ∀ i z, dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 →
      ‖v i z‖ ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) * A₂)
    (hDsup : ∀ μ i z, dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 →
      ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) z‖ ≤ A₂)
    (μ i : Fin 4) {j : ℕ} (hjq : j ≤ (q.1 : ℕ) + 1) (hjk : j ≤ S.k) (y : Site (SequenceAverages.N0 S))
    (hy : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 7 / 4 * sM S q.1)
    {x x' : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))}
    (hx : Blocks.dinf x y < S.L ^ j) (hx' : Blocks.dinf x' y < S.L ^ j) (hd : Blocks.d1 x x' ≤ S.L ^ j)
    (hp : IsShortest x x' γ) :
    ‖Ad (V.hol γ) (((hWDir S hM hR hD q (x' + unit _ μ) - hWDir S hM hR hD q x' : ℝ) : ℂ) • v i x') -
        ((hWDir S hM hR hD q (x + unit _ μ) - hWDir S hM hR hD q x : ℝ) : ℂ) • v i x‖ ≤
      5 * ((Blocks.d1 x x' : ℝ) * (SequenceAverages.a0 S ^ 2 * A₂ / sM S q.1 *
        (5 * (776 * max C1 3 * S.L + 3) + (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2))) := by
  set Kh : ℝ := 776 * max C1 3 * S.L + 3 with hKh
  set K2 : ℝ := 1000 * C2 + 6000000 * max C1 3 ^ 2 with hK2
  have hKh0 : 0 ≤ Kh := by
    have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    positivity
  have hK20 : 0 ≤ K2 := by positivity
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε1 : ε ≤ 1 / 2 := le_trans (le_mul_of_one_le_left hε (one_le_pow₀ hL1)) hsmall
  have hAdV : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 → ∀ Z : Mat,
      ‖Ad (V.val b) Z‖ ≤ 5 * ‖Z‖ := fun b hb Z =>
    RetainedUnit.norm_Ad_val_frame_le V u hu (enl q 5) B' hε hε1 hB' hV b hb Z
  set g : Site (SequenceAverages.N0 S) → ℝ :=
    fun z => hWDir S hM hR hD q (z + unit _ μ) - hWDir S hM hR hD q z with hg
  set f : Site (SequenceAverages.N0 S) → Mat := fun z => ((g z : ℝ) : ℂ) • v i z with hf
  have hball := path_in_cube hjk hLT hp hx hx'
  -- the sites of the path lie within `(11/4)s_j`
  have hnear (w : Site (SequenceAverages.N0 S)) (hw : Blocks.dinf w y ≤ S.L ^ j - 1) :
      dist (S.ef w) (cubeC hM hR (q := q)) ≤ 11 / 4 * sM S q.1 :=
    cube_near y hy hjq (hw.trans (Nat.sub_le _ _))
  have h3 (w : Site (SequenceAverages.N0 S)) (hw : Blocks.dinf w y ≤ S.L ^ j - 1) :
      dist (S.ef w) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have := hnear w hw
    linarith
  -- `|g| ≤ K_h a₀/s_j`
  have hgle (z : Site (SequenceAverages.N0 S)) : |g z| ≤ Kh / sM S q.1 * SequenceAverages.a0 S := by
    refine (hWDir_lip S hM hR hD hC10 hC1 q (z + unit _ μ) z).trans (mul_le_mul_of_nonneg_left ?_
      (div_nonneg hKh0 hs.le))
    have h1 : (Blocks.dinf (z + unit _ μ) z : ℝ) ≤ 1 := by exact_mod_cast dinf_add_unit z μ
    calc (Blocks.dinf (z + unit _ μ) z : ℝ) * SequenceAverages.a0 S ≤ 1 * SequenceAverages.a0 S :=
          mul_le_mul_of_nonneg_right h1 ha0.le
      _ = _ := one_mul _
  have hā : SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) ≤ sM S q.1 := by
    have h1 : (S.L : ℝ) ^ ((q.1 : ℕ) - 1) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL1 (by omega)
    have := pow_succ_a0_le (S := S) q.1 hM
    nlinarith
  -- the bound on one bond
  have hbond : ∀ b ∈ γ, ‖bondDiff V f b‖ ≤
      SequenceAverages.a0 S ^ 2 * A₂ / sM S q.1 * (5 * Kh + K2 * S.L ^ 2) := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := hball b hb
    have e : bondDiff V f b = ((g b.plus : ℝ) : ℂ) • bondDiff V (v i) b +
        ((g b.plus - g b.site : ℝ) : ℂ) • v i b.site := by
      simp only [bondDiff, hf, Ad_smul]
      push_cast
      module
    rw [e]
    have hbD := bondDiff_frame_le V hAdV (v i) b ⟨mem_enl5_of_le (hnear _ hb1), mem_enl5_of_le (hnear _ hb2)⟩
      (hDsup b.dir i b.site (h3 _ hb1)) (hDsup b.dir i b.plus (h3 _ hb2))
    have t1 : ‖((g b.plus : ℝ) : ℂ) • bondDiff V (v i) b‖ ≤
        Kh / sM S q.1 * SequenceAverages.a0 S * (5 * (SequenceAverages.a0 S * A₂)) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hgle _) hbD (norm_nonneg _) (by positivity)
    have t2 : ‖((g b.plus - g b.site : ℝ) : ℂ) • v i b.site‖ ≤
        K2 * S.L ^ 2 * SequenceAverages.a0 S ^ 2 / sM S q.1 ^ 2 * (sM S q.1 * A₂) := by
      by_cases hin : b.site ∈ Dset
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have h2nd := hWDir_second_sh hD hC10 hC1 hC20 hC2 q (hDset _ hin) b.pos b.dir true μ
        have e2 : g b.plus - g b.site = hWDir S hM hR hD q (b.site + sh b.pos b.dir + sh true μ) -
            hWDir S hM hR hD q (b.site + sh b.pos b.dir) - hWDir S hM hR hD q (b.site + sh true μ) +
              hWDir S hM hR hD q b.site := by
          simp only [hg, plus_eq_sh, add_sh_true]
          ring
        rw [e2]
        have hv := (hval i b.site (h3 _ hb1)).trans
          (mul_le_mul_of_nonneg_right hā hA₂)
        exact mul_le_mul h2nd hv (norm_nonneg _) (by positivity)
      · rw [hv0 i b.site hin, smul_zero, norm_zero]
        positivity
    calc _ ≤ Kh / sM S q.1 * SequenceAverages.a0 S * (5 * (SequenceAverages.a0 S * A₂)) +
          K2 * S.L ^ 2 * SequenceAverages.a0 S ^ 2 / sM S q.1 ^ 2 * (sM S q.1 * A₂) :=
          (norm_add_le _ _).trans (add_le_add t1 t2)
      _ = _ := by field_simp
  -- the initial segments of `γ` change norms by at most `5`
  have hpre : ∀ π : List (Bond (SequenceAverages.N0 S)), π <+: γ → ∀ Z : Mat,
      ‖Ad (1 : GLN) (Ad (V.hol π) Z)‖ ≤ 5 * ‖Z‖ := by
    intro π hπ Z
    rw [Ad_one]
    obtain ⟨t, ht⟩ := hπ
    have hpath : IsPath x π := by
      have := hp.1
      rw [← ht] at this
      exact (isPath_append.1 this).1
    have hπQ : ∀ b ∈ π, b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 := fun b hb => by
      have hbγ : b ∈ γ := by rw [← ht]; exact List.mem_append_left _ hb
      exact ⟨mem_enl5_of_le (hnear _ (hball b hbγ).1), mem_enl5_of_le (hnear _ (hball b hbγ).2)⟩
    have h1 := RetainedUnit.norm_Ad_hol_frame_le V u hu (enl q 5) B' hε hB' hV π x
      (CoreLean.SFBounds.chain_of_isPath π x hpath) hπQ Z
    have hlen : (π.length : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by
      have h1 : π.length ≤ γ.length := by rw [← ht, List.length_append]; omega
      have h2 : γ.length ≤ S.L ^ ((q.1 : ℕ) + 1) := by
        rw [hp.2.2]
        exact hd.trans (Nat.pow_le_pow_right S.Lpos hjq)
      exact_mod_cast h1.trans h2
    have ht1 : (π.length : ℝ) * ε ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hlen hε).trans hsmall
    have he := four_exp_sub_le (mul_nonneg (Nat.cast_nonneg _) hε) ht1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    nlinarith
  have htel := telescope_le V f γ x 1 hp.1 hpre
  rw [Ad_one, hp.2.1] at htel
  have hsum : (γ.map fun b => ‖bondDiff V f b‖).sum ≤
      (Blocks.d1 x x' : ℝ) * (SequenceAverages.a0 S ^ 2 * A₂ / sM S q.1 * (5 * Kh + K2 * S.L ^ 2)) := by
    have h1 := List.sum_le_length_nsmul (γ.map fun b => ‖bondDiff V f b‖)
      (SequenceAverages.a0 S ^ 2 * A₂ / sM S q.1 * (5 * Kh + K2 * S.L ^ 2)) (by
        intro t ht
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
        exact hbond b hb)
    rw [List.length_map, nsmul_eq_mul, hp.2.2] at h1
    exact h1
  exact htel.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))

omit [NeZero N] in
/-- `|(x + e) − (x' + e)|₁ = |x − x'|₁`. -/
lemma d1_add_unit {n : ℕ} [NeZero n] (x x' : Site n) (μ : Fin 4) :
    Blocks.d1 (x + unit n μ) (x' + unit n μ) = Blocks.d1 x x' := by
  unfold Blocks.d1
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

/-- `t ≤ t^β` for `0 < t ≤ 1`, `β ≤ 1`. -/
lemma le_rpow_of_le_one {t β : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hβ1 : β ≤ 1) : t ≤ t ^ β := by
  calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
    _ ≤ t ^ β := Real.rpow_le_rpow_of_exponent_ge ht ht1 hβ1

include hme heM in
/-- **One Hölder quotient of `D_𝐔(h_□v)`** at a point `y ∈ 𝐁`, with the transports of `𝐔`: at most
`(C_{H,1} + C_{H,2})A₂`, `C_{H,1} = 9(1 + K_h) + 5(5K_h + K₂L²)`, `C_{H,2} = (2 + 2e⁸)(1 + K_h)`. It vanishes unless the
cube of `y` meets `{h_□ ≠ 0}` up to one bond (`near_of_cube_meets`). For `|x − x'|₁ ≤ a_y`: the frame defect
(`frame_defect_gen`), the `V`-modulus of `D_Vv` and the oscillation of `h_□` for `h_□D_Vv`, and the telescoped term
(`tele_gv_le`); for `|x − x'|₁ > a_y` the quotient factor is at most `1` and the transports change norms by at most
`1 + 2e⁸` (`hol_frame_le_gen`, `|x − x'|₁ε ≤ 4`). -/
lemma holder_pair_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (hLT : 10 < S.L ^ S.mT)
    (U V : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (B B' : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B μ x‖ ≤ ε)
    (hB' : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B' μ x‖ ≤ ε)
    (hU : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      U.val b = ((RetainedUnit.W2 (0 : Form1 N _) B).gauge u).val b)
    (hV : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      V.val b = ((RetainedUnit.W2 (0 : Form1 N _) B').gauge u).val b)
    (hsmall : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * ε ≤ 1 / 2)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (v : Form1 N (SequenceAverages.N0 S)) (Dset : Set (Site (SequenceAverages.N0 S)))
    (hDset : ∀ z ∈ Dset, S.ef z ∈ ΩD) (hv0 : ∀ i z, z ∉ Dset → v i z = 0) {A₂ : ℝ} (hA₂ : 0 ≤ A₂)
    (hUV : ∀ μ z, z ∈ Dset ∨ z + unit _ μ ∈ Dset → U μ z = V μ z)
    (hval : ∀ i z, dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 →
      ‖v i z‖ ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) * A₂)
    (hDsup : ∀ μ i z, dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 →
      ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) z‖ ≤ A₂)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hDmod : ∀ y : WalkLocal.Bp S, dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 7 / 4 * sM S q.1 →
      S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 → ∀ μ i x x' (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 → x ≠ x' →
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (V.hol γ) (Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) x') -
          Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) x‖ ≤
        ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ β * A₂)
    (y : WalkLocal.Bp S) (μ i : Fin 4) (x x' : Site (SequenceAverages.N0 S))
    (γ : List (Bond (SequenceAverages.N0 S))) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1)
    (hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1) (hne : x ≠ x') (hp : IsShortest x x' γ) :
    ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) *
      ‖Ad (U.hol γ) (Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ
          (fun z => ((hWDir S hM hR hD q z : ℝ) : ℂ) • v i z) x') -
        Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ (fun z => ((hWDir S hM hR hD q z : ℝ) : ℂ) • v i z) x‖ ≤
      ((9 * (1 + (776 * max C1 3 * S.L + 3)) +
          5 * (5 * (776 * max C1 3 * S.L + 3) + (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2)) +
        (2 + 2 * Real.exp 8) * (1 + (776 * max C1 3 * S.L + 3))) * A₂ := by
  set Kh : ℝ := 776 * max C1 3 * S.L + 3 with hKh
  set K2 : ℝ := 1000 * C2 + 6000000 * max C1 3 ^ 2 with hK2
  set h : Site (SequenceAverages.N0 S) → ℝ := hWDir S hM hR hD q with hhdef
  set E : Site (SequenceAverages.N0 S) → Mat :=
    fun z => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ (fun z => ((h z : ℝ) : ℂ) • v i z) z with hE
  have hKh0 : 0 ≤ Kh := by
    have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    positivity
  have hK20 : 0 ≤ K2 := by positivity
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hEle : ∀ z, ‖E z‖ ≤ (1 + Kh) * A₂ := fun z =>
    E_le hme heM hD hq U V hC10 hC1 v Dset hv0 hA₂ hUV hval hDsup μ i z
  have hCH1 : 0 ≤ 9 * (1 + Kh) + 5 * (5 * Kh + K2 * S.L ^ 2) := by positivity
  have hCH2 : 0 ≤ (2 + 2 * Real.exp 8) * (1 + Kh) := by positivity
  have hd1pos : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
  have haB := WalkLocal.aB_pos S y
  have hrat : 0 < (Blocks.d1 x x' : ℝ) / WalkLocal.aB S y := div_pos hd1pos haB
  have hfac0 : 0 ≤ ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) := Real.rpow_nonneg hrat.le _
  -- the quotient vanishes unless the cube of `y` meets `{h_□ ≠ 0}` up to one bond
  by_cases hE0 : E x = 0 ∧ E x' = 0
  · show ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) * ‖Ad (U.hol γ) (E x') - E x‖ ≤ _
    rw [hE0.1, hE0.2]
    simp only [Ad, mul_zero, zero_mul, sub_zero, norm_zero, mul_zero]
    exact mul_nonneg (add_nonneg hCH1 hCH2) hA₂
  have hw : ∃ w, Blocks.dinf w y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ E w ≠ 0 := by
    by_cases h1 : E x = 0
    · exact ⟨x', hx', fun h2 => hE0 ⟨h1, h2⟩⟩
    · exact ⟨x, hx, h1⟩
  obtain ⟨w, hwy, hEw⟩ := hw
  have hw0 : ∃ w0, h w0 ≠ 0 ∧ Blocks.dinf w w0 ≤ 1 := by
    by_cases h1 : h w = 0
    · by_cases h2 : h (w + unit _ μ) = 0
      · exfalso
        apply hEw
        show Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ (fun z => ((h z : ℝ) : ℂ) • v i z) w = 0
        rw [Dfw_hv_frame U V h (v i) μ w (fun _ hw => hUV μ w (dset_of_ne hv0 hw)), h1, h2]
        simp
      · refine ⟨w + unit _ μ, h2, ?_⟩
        rw [Blocks.dinf_comm]
        exact dinf_add_unit w μ
    · exact ⟨w, h1, dinf_self_le_one w⟩
  obtain ⟨w0, hw0, hww0⟩ := hw0
  obtain ⟨hyc, hscy, -⟩ := near_of_cube_meets hme heM hD hq y hwy hw0 hww0
  have hjk : S.toDomSeq.sc y.1 ≤ S.k := Blocks.DomSeq.sc_le _ _
  have hcube : ∀ z, Blocks.dinf z y.1 ≤ S.L ^ S.toDomSeq.sc y.1 - 1 → z ∈ enl q 5 := fun z hz =>
    mem_enl5_of_le (cube_near y.1 hyc hscy (hz.trans (Nat.sub_le _ _)))
  have haBeq : WalkLocal.aB S y = (S.L : ℝ) ^ S.toDomSeq.sc y.1 := rfl
  have haBε : WalkLocal.aB S y * ε ≤ 1 / 2 := by
    rw [haBeq]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hscy) hε).trans hsmall
  have haBs : SequenceAverages.a0 S * WalkLocal.aB S y ≤ sM S q.1 := by
    rw [haBeq]
    have h1 : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL1 hscy
    have := pow_succ_a0_le (S := S) q.1 hM
    nlinarith
  show ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) * ‖Ad (U.hol γ) (E x') - E x‖ ≤ _
  by_cases hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1
  · -- `|x − x'|₁ ≤ a_y`
    have hdR : (Blocks.d1 x x' : ℝ) ≤ WalkLocal.aB S y := by rw [haBeq]; exact_mod_cast hd
    have hrat1 : (Blocks.d1 x x' : ℝ) / WalkLocal.aB S y ≤ 1 := (div_le_one haB).2 hdR
    set ρ := ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ β with hρ
    have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hrat.le _
    -- the frame defect
    have hfr := frame_defect_gen hLT U V u hu B B' hε hB hB' hU hV hsmall hscy hjk y.1 hcube x x' γ hx hx' hne hd
      hp hβ1 (E x')
    rw [← haBeq] at hfr
    have t1 : ‖Ad (V.hol γ) (E x') - Ad (U.hol γ) (E x')‖ ≤ ρ * (8 * ((1 + Kh) * A₂)) := by
      refine hfr.trans ?_
      have h16 : 16 * WalkLocal.aB S y * ε ≤ 8 := by linarith
      calc ρ * (16 * WalkLocal.aB S y * ε) * ‖E x'‖ ≤ ρ * 8 * ((1 + Kh) * A₂) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h16 hρ0) (hEle x') (norm_nonneg _) (by positivity)
        _ = _ := by ring
    -- the decomposition at the frame
    have hEx := Dfw_hv_frame U V h (v i) μ x (fun _ hw => hUV μ x (dset_of_ne hv0 hw))
    have hEx' := Dfw_hv_frame U V h (v i) μ x' (fun _ hw => hUV μ x' (dset_of_ne hv0 hw))
    set Dv := Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) with hDv
    have e : Ad (V.hol γ) (E x') - E x =
        (((h (x' + unit _ μ) : ℝ) : ℂ) • (Ad (V.hol γ) (Dv x') - Dv x) +
          ((h (x' + unit _ μ) - h (x + unit _ μ) : ℝ) : ℂ) • Dv x) +
        (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ •
          (Ad (V.hol γ) (((h (x' + unit _ μ) - h x' : ℝ) : ℂ) • v i x') -
            ((h (x + unit _ μ) - h x : ℝ) : ℂ) • v i x) := by
      show Ad (V.hol γ) (Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ (fun z => ((h z : ℝ) : ℂ) • v i z) x') -
          Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ (fun z => ((h z : ℝ) : ℂ) • v i z) x = _
      rw [hEx, hEx', Ad_add, Ad_smul, Ad_smul]
      push_cast
      module
    -- the term `h_□D_Vv`
    have hosc := osc_le hD q hC10 hC1 hβ1 (x := x + unit _ μ) (x' := x' + unit _ μ)
      (fun h' => hne (add_right_cancel h')) (a := WalkLocal.aB S y) (by rw [d1_add_unit]; exact hdR)
    rw [d1_add_unit] at hosc
    have hhh : |h (x' + unit _ μ) - h (x + unit _ μ)| ≤ ρ * Kh := by
      refine hosc.trans (mul_le_mul_of_nonneg_left ?_ hρ0)
      rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hs]
      exact mul_le_mul_of_nonneg_left haBs hKh0
    have hhx := ((toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S (x' + unit _ μ)))
    have hmod := hDmod y (by linarith) hscy μ i x x' γ hx hx' hne hd hp
    have hDvx : ‖Dv x‖ ≤ A₂ := hDsup μ i x (by
      have := cube_near y.1 hyc hscy hx.le
      linarith)
    have t2 : ‖((h (x' + unit _ μ) : ℝ) : ℂ) • (Ad (V.hol γ) (Dv x') - Dv x) +
        ((h (x' + unit _ μ) - h (x + unit _ μ) : ℝ) : ℂ) • Dv x‖ ≤ ρ * ((1 + Kh) * A₂) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ h (x' + unit _ μ) from hhx.1)]
      calc h (x' + unit _ μ) * ‖Ad (V.hol γ) (Dv x') - Dv x‖ +
            |h (x' + unit _ μ) - h (x + unit _ μ)| * ‖Dv x‖ ≤ 1 * (ρ * A₂) + ρ * Kh * A₂ :=
            add_le_add (mul_le_mul hhx.2 hmod (norm_nonneg _) zero_le_one)
              (mul_le_mul hhh hDvx (norm_nonneg _) (by positivity))
        _ = _ := by ring
    -- the telescoped term
    have htel := tele_gv_le hD hLT V u hu B' hε hB' hV hsmall hC10 hC1 hC20 hC2 v Dset hDset hv0 hA₂ hval hDsup
      μ i hscy hjk y.1 hyc hx hx' hd hp
    have t3 : ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ •
        (Ad (V.hol γ) (((h (x' + unit _ μ) - h x' : ℝ) : ℂ) • v i x') -
          ((h (x + unit _ μ) - h x : ℝ) : ℂ) • v i x)‖ ≤ ρ * (5 * (5 * Kh + K2 * S.L ^ 2) * A₂) := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      have hd1a : (Blocks.d1 x x' : ℝ) * SequenceAverages.a0 S / sM S q.1 ≤ ρ := by
        have h1 : (Blocks.d1 x x' : ℝ) * SequenceAverages.a0 S / sM S q.1 ≤
            (Blocks.d1 x x' : ℝ) / WalkLocal.aB S y := by
          rw [div_le_div_iff₀ hs haB]
          calc (Blocks.d1 x x' : ℝ) * SequenceAverages.a0 S * WalkLocal.aB S y =
                (Blocks.d1 x x' : ℝ) * (SequenceAverages.a0 S * WalkLocal.aB S y) := by ring
            _ ≤ (Blocks.d1 x x' : ℝ) * sM S q.1 := mul_le_mul_of_nonneg_left haBs hd1pos.le
        exact h1.trans (le_rpow_of_le_one hrat hrat1 hβ1)
      calc (SequenceAverages.a0 S)⁻¹ * ‖Ad (V.hol γ) (((h (x' + unit _ μ) - h x' : ℝ) : ℂ) • v i x') -
            ((h (x + unit _ μ) - h x : ℝ) : ℂ) • v i x‖ ≤
            (SequenceAverages.a0 S)⁻¹ * (5 * ((Blocks.d1 x x' : ℝ) * (SequenceAverages.a0 S ^ 2 * A₂ / sM S q.1 *
              (5 * Kh + K2 * S.L ^ 2)))) := mul_le_mul_of_nonneg_left htel (inv_nonneg.2 ha0.le)
        _ = (Blocks.d1 x x' : ℝ) * SequenceAverages.a0 S / sM S q.1 * (5 * (5 * Kh + K2 * S.L ^ 2) * A₂) := by
            field_simp
        _ ≤ ρ * (5 * (5 * Kh + K2 * S.L ^ 2) * A₂) :=
            mul_le_mul_of_nonneg_right hd1a (by positivity)
    have hsum : ‖Ad (U.hol γ) (E x') - E x‖ ≤ ρ * ((9 * (1 + Kh) + 5 * (5 * Kh + K2 * S.L ^ 2)) * A₂) := by
      have e2 : Ad (U.hol γ) (E x') - E x =
          -(Ad (V.hol γ) (E x') - Ad (U.hol γ) (E x')) + (Ad (V.hol γ) (E x') - E x) := by abel
      rw [e2, e]
      calc _ ≤ ‖Ad (V.hol γ) (E x') - Ad (U.hol γ) (E x')‖ +
            (‖((h (x' + unit _ μ) : ℝ) : ℂ) • (Ad (V.hol γ) (Dv x') - Dv x) +
              ((h (x' + unit _ μ) - h (x + unit _ μ) : ℝ) : ℂ) • Dv x‖ +
            ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ •
              (Ad (V.hol γ) (((h (x' + unit _ μ) - h x' : ℝ) : ℂ) • v i x') -
                ((h (x + unit _ μ) - h x : ℝ) : ℂ) • v i x)‖) := by
            refine (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_neg _)) (norm_add_le _ _))
        _ ≤ ρ * (8 * ((1 + Kh) * A₂)) + (ρ * ((1 + Kh) * A₂) + ρ * (5 * (5 * Kh + K2 * S.L ^ 2) * A₂)) :=
            add_le_add t1 (add_le_add t2 t3)
        _ = _ := by ring
    have hcancel : ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) * ρ = 1 := by
      rw [hρ, Real.rpow_neg hrat.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hrat _).ne']
    calc ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) * ‖Ad (U.hol γ) (E x') - E x‖ ≤
          ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) *
            (ρ * ((9 * (1 + Kh) + 5 * (5 * Kh + K2 * S.L ^ 2)) * A₂)) := mul_le_mul_of_nonneg_left hsum hfac0
      _ = (9 * (1 + Kh) + 5 * (5 * Kh + K2 * S.L ^ 2)) * A₂ := by rw [← mul_assoc, hcancel, one_mul]
      _ ≤ ((9 * (1 + Kh) + 5 * (5 * Kh + K2 * S.L ^ 2)) + (2 + 2 * Real.exp 8) * (1 + Kh)) * A₂ := by
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCH2) hA₂
  · -- `|x − x'|₁ > a_y`
    push_neg at hd
    have hdR : WalkLocal.aB S y ≤ (Blocks.d1 x x' : ℝ) := by rw [haBeq]; exact_mod_cast hd.le
    have hrat1 : 1 ≤ (Blocks.d1 x x' : ℝ) / WalkLocal.aB S y := (one_le_div haB).2 hdR
    have hfac1 : ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hrat1 (neg_nonpos.2 hβ0)
    have hhol := hol_frame_le_gen hLT U u hu B hε hB hU hjk y.1 hcube hx hx' hp (E x')
    -- `|x − x'|₁ε ≤ 4`
    have hd8 : (Blocks.d1 x x' : ℝ) ≤ 8 * WalkLocal.aB S y := by
      have h1 := d1_le_four_dinf' x x'
      have h2 := Blocks.dinf_triangle x y.1 x'
      rw [Blocks.dinf_comm y.1 x'] at h2
      have h3 : Blocks.d1 x x' ≤ 8 * S.L ^ S.toDomSeq.sc y.1 := by omega
      rw [haBeq]
      exact_mod_cast h3
    have hdε : (Blocks.d1 x x' : ℝ) * ε ≤ 4 := by
      calc (Blocks.d1 x x' : ℝ) * ε ≤ 8 * WalkLocal.aB S y * ε := mul_le_mul_of_nonneg_right hd8 hε
        _ = 8 * (WalkLocal.aB S y * ε) := by ring
        _ ≤ 4 := by linarith
    have hexp : 1 + 2 * (Real.exp ((Blocks.d1 x x' : ℝ) * ε) - 1) * Real.exp ((Blocks.d1 x x' : ℝ) * ε) ≤
        1 + 2 * Real.exp 8 := by
      have e1 : Real.exp ((Blocks.d1 x x' : ℝ) * ε) ≤ Real.exp 4 := Real.exp_le_exp.2 hdε
      have e2 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
      have e3 := Real.exp_pos ((Blocks.d1 x x' : ℝ) * ε)
      have e4 := Real.one_le_exp (mul_nonneg hd1pos.le hε)
      nlinarith
    have hsum : ‖Ad (U.hol γ) (E x') - E x‖ ≤ (2 + 2 * Real.exp 8) * (1 + Kh) * A₂ := by
      calc ‖Ad (U.hol γ) (E x') - E x‖ ≤ ‖Ad (U.hol γ) (E x')‖ + ‖E x‖ := norm_sub_le _ _
        _ ≤ (1 + 2 * Real.exp 8) * ((1 + Kh) * A₂) + (1 + Kh) * A₂ :=
            add_le_add (hhol.trans (mul_le_mul hexp (hEle x') (norm_nonneg _) (by positivity))) (hEle x)
        _ = _ := by ring
    calc ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) * ‖Ad (U.hol γ) (E x') - E x‖ ≤
          1 * ((2 + 2 * Real.exp 8) * (1 + Kh) * A₂) := mul_le_mul hfac1 hsum (norm_nonneg _) zero_le_one
      _ ≤ ((9 * (1 + Kh) + 5 * (5 * Kh + K2 * S.L ^ 2)) + (2 + 2 * Real.exp 8) * (1 + Kh)) * A₂ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCH1) hA₂

include hme heM in
/-- **The field norm of `h_□v`** (core l. 10051): at every point `y ∈ 𝐁`,
`N_y(h_□v) ≤ ((2 + K_h) + C_{H,1} + C_{H,2})A₂` — the values `(a₀a_y)^{-1}‖h_□v‖ ≤ A₂` (where `h_□ ≠ 0` the scale of
the block is at least `j − 1`), the differences `‖D_𝐔(h_□v)‖ ≤ (1 + K_h)A₂` (`E_le`), and the Hölder quotients
(`holder_pair_le`). -/
theorem field_hv_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (hLT : 10 < S.L ^ S.mT)
    (U V : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (B B' : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B μ x‖ ≤ ε)
    (hB' : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B' μ x‖ ≤ ε)
    (hU : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      U.val b = ((RetainedUnit.W2 (0 : Form1 N _) B).gauge u).val b)
    (hV : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      V.val b = ((RetainedUnit.W2 (0 : Form1 N _) B').gauge u).val b)
    (hsmall : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * ε ≤ 1 / 2)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (v : Form1 N (SequenceAverages.N0 S)) (Dset : Set (Site (SequenceAverages.N0 S)))
    (hDset : ∀ z ∈ Dset, S.ef z ∈ ΩD) (hv0 : ∀ i z, z ∉ Dset → v i z = 0) {A₂ : ℝ} (hA₂ : 0 ≤ A₂)
    (hUV : ∀ μ z, z ∈ Dset ∨ z + unit _ μ ∈ Dset → U μ z = V μ z)
    (hval : ∀ i z, dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 →
      ‖v i z‖ ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) * A₂)
    (hDsup : ∀ μ i z, dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 →
      ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) z‖ ≤ A₂)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hDmod : ∀ y : WalkLocal.Bp S, dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 7 / 4 * sM S q.1 →
      S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 → ∀ μ i x x' (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 → x ≠ x' →
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (V.hol γ) (Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) x') -
          Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) x‖ ≤
        ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ β * A₂)
    (y : WalkLocal.Bp S) :
    WalkLocal.retainedBlockNorm U β (.field 4) (fun i x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x) y ≤
      ((2 + (776 * max C1 3 * S.L + 3)) +
        ((9 * (1 + (776 * max C1 3 * S.L + 3)) +
            5 * (5 * (776 * max C1 3 * S.L + 3) + (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2)) +
          (2 + 2 * Real.exp 8) * (1 + (776 * max C1 3 * S.L + 3)))) * A₂ := by
  set Kh : ℝ := 776 * max C1 3 * S.L + 3 with hKh
  set CH : ℝ := (9 * (1 + Kh) + 5 * (5 * Kh + (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2)) +
    (2 + 2 * Real.exp 8) * (1 + Kh) with hCH
  have hKh0 : 0 ≤ Kh := by
    have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    positivity
  have hCH0 : 0 ≤ CH := by positivity
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  -- the block part
  have hblk : ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1,
      (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ * ‖fun i => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x‖ +
        ‖fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2
          ((fun i x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x) j.1) x‖ ≤ (2 + Kh) * A₂ := by
    intro x hx
    have hD1 : ‖fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2
        ((fun i x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x) j.1) x‖ ≤ (1 + Kh) * A₂ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
        E_le hme heM hD hq U V hC10 hC1 v Dset hv0 hA₂ hUV hval hDsup j.2 j.1 x
    have hV1 : (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ *
        ‖fun i => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x‖ ≤ A₂ := by
      by_cases h0 : hWDir S hM hR hD q x = 0
      · simp only [h0, Complex.ofReal_zero, zero_smul]
        rw [show (fun _ : Fin 4 => (0 : Mat)) = 0 from rfl, norm_zero, mul_zero]
        exact hA₂
      have hxc := near_of_h_ne hD h0 (dinf_self_le_one x)
      have hsc := SFBounds.sc_of_mem_blk S y.2 hx
      have hge := sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) (x := x) (by
        have := sM_pos (S := S) q.1; linarith)
      have hā : SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) ≤ SequenceAverages.a0 S * WalkLocal.aB S y := by
        show _ ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1
        rw [← hsc]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) ha0.le
      have hpos := mul_pos ha0 (WalkLocal.aB_pos S y)
      have hh : 0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 := (toDomainsDirichlet S hM hR hD).pu_mem q _
      have hvec : ‖fun i => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x‖ ≤
          SequenceAverages.a0 S * WalkLocal.aB S y * A₂ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.1]
        calc hWDir S hM hR hD q x * ‖v i x‖ ≤ 1 * (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) * A₂) :=
              mul_le_mul hh.2 (hval i x hxc) (norm_nonneg _) zero_le_one
          _ ≤ SequenceAverages.a0 S * WalkLocal.aB S y * A₂ := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right hā hA₂
      rw [inv_mul_le_iff₀ hpos]
      exact hvec
    calc _ ≤ A₂ + (1 + Kh) * A₂ := add_le_add hV1 hD1
      _ = (2 + Kh) * A₂ := by ring
  -- the Hölder part
  have hhol : ∀ t ∈ {t | ∃ (j : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S))
      (γ : List (Bond (SequenceAverages.N0 S))), Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
      Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧ IsShortest x x' γ ∧
      t = ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) *
        ‖Ad (U.hol γ) (Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2
            ((fun i x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x) j.1) x') -
          Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2
            ((fun i x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x) j.1) x‖}, t ≤ CH * A₂ := by
    rintro t ⟨j, x, x', γ, hx, hx', hne, hp, rfl⟩
    exact holder_pair_le hme heM hD hq hLT U V u hu B B' hε hB hB' hU hV hsmall hC10 hC1 hC20 hC2 v Dset hDset hv0
      hA₂ hUV hval hDsup hβ0 hβ1 hDmod y j.2 j.1 x x' γ hx hx' hne hp
  have h1 := Real.sSup_le (s := {t | ∃ x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1,
      t = (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ * ‖fun i => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x‖ +
        ‖fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2
          ((fun i x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x) j.1) x‖})
    (fun t ⟨x, hx, ht⟩ => ht ▸ hblk x hx) (mul_nonneg (by linarith) hA₂)
  have h2 := Real.sSup_le hhol (mul_nonneg hCH0 hA₂)
  calc WalkLocal.retainedBlockNorm U β (.field 4) (fun i x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x) y ≤
        (2 + Kh) * A₂ + CH * A₂ := add_le_add h1 h2
    _ = ((2 + Kh) + CH) * A₂ := by ring

end WalkFamilies
end CoreLean

end
