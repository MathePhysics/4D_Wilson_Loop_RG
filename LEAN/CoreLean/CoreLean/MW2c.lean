module

public import CoreLean.DW2a
public import CoreLean.VW3c5
public import CoreLean.VW3e1

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the block norm of the second entry

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv), *the second entry* (l. 10422–10427): at a point `y` of `𝐁` near
a cube `□''` with `vxSize □'' β Φ < γ` (the condition of `𝔔^γ_v(□'')`), with `a_y ≤ La_{j''}`, `Δ̃(y)` and its
neighbours in `□̃''⁹`, the configuration agreeing near `Δ̃(y)` with one whose transports are bounded by `2`, the block
norm of `𝔰_𝐉 = (K, ψ, p)` satisfies `[𝔰_𝐉]_y ≤ C_se γ a_y^{-3}` with `C_se = L³ + 2(1 + (2⁸ + 2)L)L²`. The moduli at the
scale of `y` are obtained from those at the scale of `□''` by `hold_conv` (the pairs at a distance above `L^{j''}` by
the suprema and the transports, `ball_transport`).
* `cse`, `sup_piece`, `hold_piece`, `second_entry_bound`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The constant `C_se = L³ + 2(1 + (2⁸ + 2)L)L²` of the second entry. -/
def cse (S : SeqDom) : ℝ := (S.L : ℝ) ^ 3 + 2 * (1 + (2 ^ 8 + 2) * (S.L : ℝ)) * (S.L : ℝ) ^ 2

omit [NeZero N] in
lemma cse_nonneg (S : SeqDom) : 0 ≤ cse S := by unfold cse; positivity

/-- The modulus at `y` from the quotients at the scale `j''` and the suprema. -/
lemma hold_piece (hLT : 10 < S.L ^ S.mT) (q : Cube S hM hR) (V : Config N (SequenceAverages.N0 S)) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (y : Bp S) (hV : VectorBlockTransports S V y 2)
    (haB : aB S y ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ)) {ι : Type*} (f : ι → Fine → Mat) {A : ℝ} (hA0 : 0 ≤ A)
    (hsup : ∀ i, ∀ z ∈ blockTilde y, ‖f i z‖ ≤ A)
    (hhold : ∀ i (x x' : Fine) (π : List (Bond (SequenceAverages.N0 S))), x ∈ blockTilde y → x' ∈ blockTilde y →
      x ≠ x' → IsShortest x x' π → Blocks.d1 x x' ≤ S.L ^ (q.1 : ℕ) →
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (q.1 : ℕ)) ^ (-β) * ‖Ad (V.hol π) (f i x') - f i x‖ ≤ A) :
    localHolder V β f y ≤ (S.L : ℝ) * (A + (2 ^ 8 + 1) * A) := by
  have hT := ball_transport hLT y hV
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  refine Real.sSup_le ?_ (by positivity)
  rintro t ⟨i, x, x', π, hx, hx', hne, hπ, rfl⟩
  exact hold_conv y hβ0 hβ1 haB hne π (f i x) (f i x') (hsup i x hx) (hsup i x' hx') (by norm_num)
    (hT x x' π hx hx' hπ _) hA0 (hhold i x x' π hx hx' hne hπ)

/-- **The block norm of the second entry** near a cube of `𝔔^γ_v`. -/
theorem second_entry_bound (hLT : 10 < S.L ^ S.mT) (q : Cube S hM hR) (Φ : Quad S N)
    (V : Config N (SequenceAverages.N0 S)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ)
    (hvx : vxSize q β Φ < γ) (y : Bp S) (hV : VectorBlockTransports S V y 2)
    (hball : ∀ μ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf (x + unit _ μ) y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → Φ.U μ x = V μ x)
    (haB : aB S y ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ))
    (hin9 : ∀ p, Blocks.dinf p y.1 ≤ 3 * S.L ^ S.toDomSeq.sc y.1 → p ∈ enl q 9) :
    (divKind (N := N) (S := S) β).blk Φ.U (Φ.K, Φ.ψ, Φ.p) y ≤
      cse S * γ * WalkLocal.vectorBlockSpacing S y.1 ^ (-3 : ℤ) := by
  have hvbs : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  have ha0 := SequenceAverages.a0_pos S
  have haB0 := aB_pos S y
  have hvb0 : 0 < SequenceAverages.a0 S * aB S y := mul_pos ha0 haB0
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have hsp2 : 0 < sp S.L S.k q.1 ^ 2 := by positivity
  have hsp3 : 0 < sp S.L S.k q.1 ^ 3 := by positivity
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hpos : 1 ≤ S.L ^ S.toDomSeq.sc y.1 := Nat.one_le_pow _ _ S.Lpos
  set A := γ / sp S.L S.k q.1 ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set vb := SequenceAverages.a0 S * aB S y with hvb
  -- the sites near `y`
  have hnear : ∀ (x : Fine), x ∈ blockTilde y → ∀ μ ν : Fin 4,
      x ∈ enl q 9 ∧ x + unit _ μ ∈ enl q 9 ∧ x + unit _ ν ∈ enl q 9 ∧ x + unit _ μ + unit _ ν ∈ enl q 9 := by
    intro x hx μ ν
    have h0 : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := hx
    have h1 := dinf_add_succ (μ := μ) h0.le
    have h2 := dinf_add_succ (μ := ν) h0.le
    have h3 := dinf_add_succ (μ := ν) h1
    exact ⟨hin9 _ (by omega), hin9 _ (by omega), hin9 _ (by omega), hin9 _ (by omega)⟩
  have hpath : ∀ (x x' : Fine) (π : List (Bond (SequenceAverages.N0 S))), x ∈ blockTilde y → x' ∈ blockTilde y →
      IsShortest x x' π → pathIn (enl q 9) π := fun x x' π hx hx' hπ b hb => by
    obtain ⟨h1, h2⟩ := path_in_cube (Blocks.DomSeq.sc_le _ _) hLT hπ hx hx' b hb
    exact ⟨hin9 _ (by omega), hin9 _ (by omega)⟩
  -- the field strength `K`
  have hKs : ∀ (i : Fin 4 × Fin 4), ∀ z ∈ blockTilde y, ‖Φ.K i.1 i.2 z‖ ≤ A := fun i z hz => by
    obtain ⟨a1, a2, a3, a4⟩ := hnear z hz i.1 i.2
    have := vx_sup_K hvx (μ := i.1) (ν := i.2) ⟨a1, a2, a3, a4⟩
    rw [hA, le_div_iff₀ hsp2, mul_comm]
    exact this
  have hKh : ∀ (i : Fin 4 × Fin 4) (x x' : Fine) (π : List (Bond (SequenceAverages.N0 S))), x ∈ blockTilde y →
      x' ∈ blockTilde y → x ≠ x' → IsShortest x x' π → Blocks.d1 x x' ≤ S.L ^ (q.1 : ℕ) →
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (q.1 : ℕ)) ^ (-β) *
        ‖Ad (V.hol π) (Φ.K i.1 i.2 x') - Φ.K i.1 i.2 x‖ ≤ A := by
    intro i x x' π hx hx' hne hπ hd
    obtain ⟨a1, a2, a3, a4⟩ := hnear x hx i.1 i.2
    obtain ⟨b1, b2, b3, b4⟩ := hnear x' hx' i.1 i.2
    have := vx_hold_K hvx (μ := i.1) (ν := i.2) ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ hne hd hπ (hpath x x' π hx hx' hπ)
    rw [hol_congr_ball hLT y hball hπ hx hx'] at this
    rw [hA, le_div_iff₀ hsp2]
    linarith
  -- the potential `ψ`
  have hψs : ∀ (i : Unit), ∀ z ∈ blockTilde y, ‖Φ.ψ z‖ ≤ A := fun _ z hz => by
    have := vx_sup_psi hvx (hnear z hz 0 0).1
    rw [hA, le_div_iff₀ hsp2, mul_comm]
    exact this
  have hψh : ∀ (i : Unit) (x x' : Fine) (π : List (Bond (SequenceAverages.N0 S))), x ∈ blockTilde y →
      x' ∈ blockTilde y → x ≠ x' → IsShortest x x' π → Blocks.d1 x x' ≤ S.L ^ (q.1 : ℕ) →
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (q.1 : ℕ)) ^ (-β) * ‖Ad (V.hol π) (Φ.ψ x') - Φ.ψ x‖ ≤ A := by
    intro _ x x' π hx hx' hne hπ hd
    have := vx_hold_psi hvx (hnear x hx 0 0).1 (hnear x' hx' 0 0).1 hne hd hπ (hpath x x' π hx hx' hπ)
    rw [hol_congr_ball hLT y hball hπ hx hx'] at this
    rw [hA, le_div_iff₀ hsp2]
    linarith
  have hKsup : supSet (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (blockTilde y) ≤ A :=
    supSet_le _ _ hA0 fun z hz => (pi_norm_le_iff_of_nonneg hA0).2 fun i => hKs i z hz
  have hψsup : supSet (fun _ : Unit => Φ.ψ) (blockTilde y) ≤ A :=
    supSet_le _ _ hA0 fun z hz => (pi_norm_le_iff_of_nonneg hA0).2 fun i => hψs i z hz
  have hKhold := hold_piece hLT q V hβ0 hβ1 y hV haB (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) hA0 hKs hKh
  have hψhold := hold_piece hLT q V hβ0 hβ1 y hV haB (fun _ : Unit => Φ.ψ) hA0 hψs hψh
  -- the current `p`
  have hp : supSet Φ.p (blockOf y : Set Fine) ≤ γ / sp S.L S.k q.1 ^ 3 := by
    refine supSet_le _ _ (by positivity) fun z hz => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
    have hz' := blockOf_sub_tilde y hz
    have := vx_sup_p hvx (μ := μ) ⟨(hnear z hz' μ μ).1, (hnear z hz' μ μ).2.1⟩
    rw [le_div_iff₀ hsp3, mul_comm]
    exact this
  -- the scales
  have hvbsp : vb ≤ S.L * sp S.L S.k q.1 := by
    rw [hvb, sp_eq_a0]
    nlinarith
  have h3 : γ / sp S.L S.k q.1 ^ 3 ≤ (S.L : ℝ) ^ 3 * γ * vb⁻¹ ^ 3 := by
    have hr : 1 ≤ (S.L : ℝ) * sp S.L S.k q.1 / vb := by rw [le_div_iff₀ hvb0]; linarith
    have hr3 : 1 ≤ ((S.L : ℝ) * sp S.L S.k q.1 / vb) ^ 3 := one_le_pow₀ hr
    rw [div_le_iff₀ hsp3]
    calc γ = γ * 1 := (mul_one γ).symm
      _ ≤ γ * ((S.L : ℝ) * sp S.L S.k q.1 / vb) ^ 3 := mul_le_mul_of_nonneg_left hr3 hγ
      _ = (S.L : ℝ) ^ 3 * γ * vb⁻¹ ^ 3 * sp S.L S.k q.1 ^ 3 := by ring
  have h2 := inv_sp_sq_le q y haB hγ
  -- the block norm
  show supSet Φ.p (blockOf y : Set Fine) + vb⁻¹ *
      (supSet (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (blockTilde y) +
        localHolder Φ.U β (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) y +
        supSet (fun _ : Unit => Φ.ψ) (blockTilde y) + localHolder Φ.U β (fun _ : Unit => Φ.ψ) y) ≤ _
  rw [localHolder_congr hLT y hball, localHolder_congr hLT y hball]
  have hsum : supSet (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (blockTilde y) +
      localHolder V β (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) y +
      supSet (fun _ : Unit => Φ.ψ) (blockTilde y) + localHolder V β (fun _ : Unit => Φ.ψ) y ≤
      2 * (1 + (2 ^ 8 + 2) * (S.L : ℝ)) * A := by
    linarith
  have hvi : 0 < vb⁻¹ := inv_pos.2 hvb0
  have e3 : vb ^ (-3 : ℤ) = vb⁻¹ ^ 3 := by rw [zpow_neg, inv_pow]; norm_cast
  rw [show WalkLocal.vectorBlockSpacing S y.1 = vb from rfl, e3]
  have hc : 0 ≤ 2 * (1 + (2 ^ 8 + 2) * (S.L : ℝ)) := by positivity
  calc supSet Φ.p (blockOf y : Set Fine) + vb⁻¹ * (supSet (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) (blockTilde y) +
        localHolder V β (fun i : Fin 4 × Fin 4 => Φ.K i.1 i.2) y +
        supSet (fun _ : Unit => Φ.ψ) (blockTilde y) + localHolder V β (fun _ : Unit => Φ.ψ) y)
      ≤ (S.L : ℝ) ^ 3 * γ * vb⁻¹ ^ 3 + vb⁻¹ * (2 * (1 + (2 ^ 8 + 2) * (S.L : ℝ)) *
          ((S.L : ℝ) ^ 2 * γ * vb⁻¹ ^ 2)) := by
        gcongr
        · exact hp.trans h3
        · exact hsum.trans (mul_le_mul_of_nonneg_left h2 hc)
    _ = cse S * γ * vb⁻¹ ^ 3 := by unfold cse; ring

/-- **The region at a point of `□̃⁴`**: `a_y ≤ La_{j''}` and the sites within `3L^{j(y)}` of `y` lie in `□̃⁹`. -/
lemma region_near4 {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (hM3 : 3 ≤ S.mM)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {y : Bp S} (hy : y.1 ∈ enl q 4) :
    aB S y ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) ∧
    ∀ p, Blocks.dinf p y.1 ≤ 3 * S.L ^ S.toDomSeq.sc y.1 → p ∈ enl q 9 := by
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hy5 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
  push_cast at hy5
  have hsc : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hpow : (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
    pow_le_pow_right₀ (by linarith) hsc
  refine ⟨?_, fun p hp => ?_⟩
  · show (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ _
    rw [← pow_succ']
    exact hpow
  · have hd := dist_ef_le_dinf p y.1
    have hp' : (Blocks.dinf p y.1 : ℝ) ≤ 3 * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by
      have : (Blocks.dinf p y.1 : ℝ) ≤ 3 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast hp
      linarith
    have he : eta S.L S.k = SequenceAverages.a0 S := rfl
    have hP := pow_succ_a0_le3 S q.1 hM3
    have h9 : (9 : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
    have hpp : 0 < (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by positivity
    have hsmall : 3 * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S ≤ sM S q.1 / 3 := by
      have : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S * 9 ≤ sM S q.1 :=
        le_trans (by nlinarith [mul_pos hpp ha0]) hP
      linarith
    have hdp : dist (S.ef p) (S.ef y.1) ≤ sM S q.1 / 3 := by
      rw [hd, he]
      nlinarith
    show dist (S.ef p) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    have := dist_triangle (S.ef p) (S.ef y.1) (cubeC hM hR (q := q))
    linarith

end WalkFamilies
end CoreLean

end
