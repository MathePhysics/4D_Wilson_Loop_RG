module

public import CoreLean.UnitFormTerms
public import CoreLean.VW3c4

@[expose] public section

/-! # `lem:vertex-walks`, terms (c), (d): the region at a quadruple and the bound of `𝒩_□`

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms (c), (d) (l. 10185–10187). At `y ∈ 𝐁 ∩ □̃⁴` with `h_□ ≠ 0` at a
site of `Δ̃(y)` (`region_setup`): the configuration agrees with the frame on the balls of radius `L^{j(y)}` about `y`
and about the points of `𝐁` of the blocks of `Δ̃(y)`, the field norms of `λ` there are those at the frame, `a_y ≤ La_j`,
and the sites at the distance `3L^{j(y)}` from `y` lie in `□̃⁹`. Then the second entry enters `comm_bound` through
`vx_sup_psi`, `vx_hold_psi` (`psi_piece`), and `[𝒩_□λ]_y ≤ ‖c‖K_cL²γ(a₀a_y)^{-2}M` (`N_bound`, `p = -2`).
* `region_setup`, `inv_sp_sq_le`, `psi_piece`, `N_bound`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds SmallFieldBlocks
  Transports

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

include hD in
/-- **The region at `y`** when `h_□ ≠ 0` at a site of `Δ̃(y)`. -/
theorem region_setup (hM3 : 3 ≤ S.mM) (hLT : 10 < S.L ^ S.mT)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (U V : Config N (SequenceAverages.N0 S))
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = U μ x)
    {β : ℝ} (u : Fine → Mat) (y : Bp S) (hy : y.1 ∈ enl q 4) {x₀ : Fine} (hx₀ : x₀ ∈ blockTilde y)
    (h0 : hWDir S hM hR hD q x₀ ≠ 0) {M : ℝ}
    (hMb : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (1 + (S.L : ℝ) ^ 2) →
      retainedBlockNorm U β (.field 1) (fun _ => u) y' ≤ M) :
    (∀ μ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf (x + unit _ μ) y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → U μ x = V μ x) ∧
    (∀ z, z ∈ blockTilde y →
      retainedBlockNorm V β (.field 1) (fun _ => u) (bcB S z) ≤ M ∧ aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y) ∧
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
  have hin : ∀ (K : ℕ) (p : Fine), K ≤ 3 * S.L ^ 2 → Blocks.dinf p y.1 ≤ K * S.L ^ S.toDomSeq.sc y.1 →
      p ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 := by
    intro K p hK hp
    have hd := near_dist hD hM3 hq hy hx₀ h0 K hp
    have hK' : (K : ℝ) + 1 ≤ 4 * (S.L : ℝ) ^ 2 := by
      have : (K : ℝ) ≤ 3 * (S.L : ℝ) ^ 2 := by exact_mod_cast hK
      nlinarith
    have hfrac : ((K : ℝ) + 1) * sM S q.1 / (S.L : ℝ) ^ 2 ≤ 4 * sM S q.1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    show dist (S.ef p) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  have h1L : 1 ≤ 3 * S.L ^ 2 := by have := Nat.one_le_pow 2 S.L S.Lpos; omega
  have h3L : 3 ≤ 3 * S.L ^ 2 := by have := Nat.one_le_pow 2 S.L S.Lpos; omega
  refine ⟨fun μ x h1 h2 => (hUV μ x (hin 1 x h1L (by simpa using h1)) (hin 1 _ h1L (by simpa using h2))).symm,
    fun z hz => ⟨?_, tilde_aB hRM4 hz⟩, ?_, fun p hp => ?_⟩
  · obtain ⟨-, -, hbc, -⟩ := tilde_region hD hM3 hq hy hx₀ h0 hz
    have hzb : Blocks.dinf z (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc z := by
      refine (dinf_bc_le z).trans ?_
      unfold Blocks.half
      omega
    have hsc : S.toDomSeq.sc (bcB S z).1 = S.toDomSeq.sc z :=
      (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S z) (SFBounds.mem_blk_bc S z)).symm
    have hscz' : S.L ^ S.toDomSeq.sc z ≤ S.L ^ 2 * S.L ^ S.toDomSeq.sc y.1 := by
      have h := tilde_aB hRM4 hz
      unfold aB at h
      rw [hsc] at h
      exact_mod_cast h
    have hball' : ∀ μ x, Blocks.dinf x (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc (bcB S z).1 →
        Blocks.dinf (x + unit _ μ) (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc (bcB S z).1 → U μ x = V μ x := by
      intro μ x h1 h2
      have hzy : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 := hz
      have hbz : Blocks.dinf (bcB S z).1 y.1 ≤ Blocks.dinf (bcB S z).1 z + Blocks.dinf z y.1 :=
        Blocks.dinf_triangle _ z _
      rw [Blocks.dinf_comm (bcB S z).1 z] at hbz
      have hK : ∀ w, Blocks.dinf w (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc (bcB S z).1 →
          Blocks.dinf w y.1 ≤ (3 * S.L ^ 2) * S.L ^ S.toDomSeq.sc y.1 := by
        intro w hw
        have := Blocks.dinf_triangle w (bcB S z).1 y.1
        rw [hsc] at hw
        have hpos : 1 ≤ S.L ^ S.toDomSeq.sc y.1 := Nat.one_le_pow _ _ S.Lpos
        have hL2 : 1 ≤ S.L ^ 2 := Nat.one_le_pow _ _ S.Lpos
        nlinarith
      exact (hUV μ x (hin _ x le_rfl (hK x h1)) (hin _ _ le_rfl (hK _ h2))).symm
    rw [← fieldNorm_congr hLT β (bcB S z) u hball']
    exact hMb (bcB S z) hbc (tilde_dF hRM1 hRM4 hz)
  · obtain ⟨-, -, -, hscy⟩ := tilde_region hD hM3 hq hy hx₀ h0 hx₀
    unfold aB
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hscy
  · have := hin 3 p h3L hp
    show dist (S.ef p) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    have h5 : dist (S.ef p) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1 := this
    push_cast at h5 ⊢
    linarith

/-- `γ/a_j² ≤ L²γ(a₀a_y)^{-2}` when `a_y ≤ La_j`. -/
lemma inv_sp_sq_le (q : Cube S hM hR) (y : Bp S) (haB : aB S y ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ)) {γ : ℝ}
    (hγ : 0 ≤ γ) : γ / sp S.L S.k q.1 ^ 2 ≤ (S.L : ℝ) ^ 2 * γ * (SequenceAverages.a0 S * aB S y)⁻¹ ^ 2 := by
  have ha0 := SequenceAverages.a0_pos S
  have haB0 := aB_pos S y
  have hsp : 0 < sp S.L S.k q.1 := Lattices.sp_pos (k := S.k) S.Lpos q.1
  have hvb : SequenceAverages.a0 S * aB S y ≤ S.L * sp S.L S.k q.1 := by
    rw [sp_eq_a0]
    nlinarith
  have hvb0 : 0 < SequenceAverages.a0 S * aB S y := mul_pos ha0 haB0
  have h2 : (SequenceAverages.a0 S * aB S y) ^ 2 ≤ (S.L * sp S.L S.k q.1) ^ 2 := pow_le_pow_left₀ hvb0.le hvb 2
  have h3 : 1 / sp S.L S.k q.1 ^ 2 ≤ (S.L : ℝ) ^ 2 / (SequenceAverages.a0 S * aB S y) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc γ / sp S.L S.k q.1 ^ 2 = γ * (1 / sp S.L S.k q.1 ^ 2) := by ring
    _ ≤ γ * ((S.L : ℝ) ^ 2 / (SequenceAverages.a0 S * aB S y) ^ 2) := mul_le_mul_of_nonneg_left h3 hγ
    _ = (S.L : ℝ) ^ 2 * γ * (SequenceAverages.a0 S * aB S y)⁻¹ ^ 2 := by rw [inv_pow]; ring

include hD in
/-- **The bound of term (d)** `𝒩_□λ = (0, c[ψ, h_□²λ], 0)`: `[𝒩_□λ]_y ≤ ‖c‖K_cL²γ(a₀a_y)^{-2}M`. -/
theorem N_bound (hM3 : 3 ≤ S.mM) (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (Φ : Quad S N) (V : Config N (SequenceAverages.N0 S))
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = Φ.U μ x)
    (hV : ∀ y : Bp S, VectorBlockTransports S V y 2) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ)
    (hvx : vxSize q β Φ < γ) (c : ℂ) (u : Fine → Mat) (y : Bp S) (hy : y.1 ∈ enl q 4) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ y' : Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (1 + (S.L : ℝ) ^ 2) →
      retainedBlockNorm Φ.U β (.field 1) (fun _ => u) y' ≤ M) :
    (divKind (N := N) (S := S) β).blk Φ.U ((0 : Form2 N (SequenceAverages.N0 S)),
      (fun x => c • brk (Φ.ψ x) (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) x)),
      (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      ‖c‖ * commK S * (S.L : ℝ) ^ 2 * γ * WalkLocal.vectorBlockSpacing S y.1 ^ (-2 : ℤ) * M := by
  have hvbs : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  have ha0 := SequenceAverages.a0_pos S
  have haB0 := aB_pos S y
  have hvb0 : 0 < SequenceAverages.a0 S * aB S y := mul_pos ha0 haB0
  have hK0 : 0 ≤ commK S := by
    unfold commK
    have := three_le_Cpu S.L
    positivity
  have hRhs : 0 ≤ ‖c‖ * commK S * (S.L : ℝ) ^ 2 * γ * WalkLocal.vectorBlockSpacing S y.1 ^ (-2 : ℤ) * M := by
    rw [hvbs]
    have : 0 ≤ (SequenceAverages.a0 S * aB S y) ^ (-2 : ℤ) := zpow_nonneg hvb0.le _
    positivity
  by_cases hnear : ∃ x₀, x₀ ∈ blockTilde y ∧ hWDir S hM hR hD q x₀ ≠ 0
  swap
  · push_neg at hnear
    refine (divKind_psi_vanish Φ.U β y _ fun x hx => ?_).trans hRhs
    change c • brk (Φ.ψ x) (((hWDir S hM hR hD q x : ℝ) : ℂ) • (((hWDir S hM hR hD q x : ℝ) : ℂ) • u x)) = 0
    rw [hnear x hx]
    simp [brk]
  obtain ⟨x₀, hx₀, h0⟩ := hnear
  obtain ⟨hball, hreg, haB, hin9⟩ := region_setup hD hM3 hLT hRM3 hq Φ.U V hUV u y hy hx₀ h0 hMb
  have hpiece := comm_bound hD hLT hRM3 q V hβ0 hβ1 u y (hV y) hM0 hreg haB c (fun (_ : Unit) => Φ.ψ) hγ
    (fun _ z hz => vx_sup_psi hvx (hin9 z (by have : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 := hz; omega)))
    (fun _ x x' π hx hx' hne hπ hd => by
      have hx1 : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := hx
      have hx1' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 := hx'
      have hpath : pathIn (enl q 9) π := fun b hb => by
        obtain ⟨h1, h2⟩ := path_in_cube (Blocks.DomSeq.sc_le _ _) hLT hπ hx1 hx1' b hb
        exact ⟨hin9 _ (by omega), hin9 _ (by omega)⟩
      have := vx_hold_psi hvx (hin9 x (by omega)) (hin9 x' (by omega)) hne hd hπ hpath
      rwa [hol_congr_ball hLT y hball hπ hx1 hx1'] at this)
  have hloc : localHolder Φ.U β (fun (_ : Unit) z => c • brk (Φ.ψ z)
      (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) z)) y =
      localHolder V β (fun (_ : Unit) z => c • brk (Φ.ψ z)
      (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) z)) y := localHolder_congr hLT y hball _ β
  rw [divKind_psi_eq, hloc]
  have hsq := inv_sp_sq_le q y haB hγ
  rw [hvbs]
  calc (SequenceAverages.a0 S * aB S y)⁻¹ *
        (supSet (fun (_ : Unit) z => c • brk (Φ.ψ z)
          (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) z)) (blockTilde y) +
        localHolder V β (fun (_ : Unit) z => c • brk (Φ.ψ z)
          (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u) z)) y)
      ≤ (SequenceAverages.a0 S * aB S y)⁻¹ *
          (‖c‖ * commK S * (γ / sp S.L S.k q.1 ^ 2) * (SequenceAverages.a0 S * aB S y) * M) :=
        mul_le_mul_of_nonneg_left hpiece (inv_nonneg.2 hvb0.le)
    _ = ‖c‖ * commK S * (γ / sp S.L S.k q.1 ^ 2) * M := by field_simp
    _ ≤ ‖c‖ * commK S * ((S.L : ℝ) ^ 2 * γ * (SequenceAverages.a0 S * aB S y)⁻¹ ^ 2) * M := by gcongr
    _ = ‖c‖ * commK S * (S.L : ℝ) ^ 2 * γ * (SequenceAverages.a0 S * aB S y) ^ (-2 : ℤ) * M := by
        rw [zpow_neg, zpow_two]
        ring

end WalkFamilies
end CoreLean

end
