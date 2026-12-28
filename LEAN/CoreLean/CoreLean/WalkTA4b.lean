module

public import CoreLean.WalkTA4

@[expose] public section

/-! # The terminal factor `h_□G'_□h_□D^*` of a transposed walk of length `0` at a configuration with a frame

BALABAN_CORE.tex, l. 9826. For a walk of length `0` the term `G'^T_ωD^*k` is `h_□G'_□h_□D^*k`. It is the same factor
at a frame configuration `V` agreeing with `U` on `□̃⁵` (`input_factor_eq`), and the Hölder norm of a piece `ζ_p` of
it reads the configuration near `p` only (`holderNorm_congr_near`); so the bound of
`scalar_dirichlet_transpose_terminal_holder` at `V` holds at `U` (`terminal_hold`). -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox CompressedInverse
  Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The terminal factor at `U` is that at a frame configuration agreeing with `U` on `□̃⁵`.** -/
theorem input_factor_eq (U V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (q : Cube)
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = V μ x)
    (b : Bool) (κ : Fin 4) (f : Fine → Mat) :
    (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q) (Dd b U κ f) =
      (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD V q) * hCDir (N := N) S hM hR hD q) (Dd b V κ f) := by
  let H := hCDir (N := N) S hM hR hD q
  have hK := (scalar_dirichlet_factor_local hM hR hme heM hD U V hM₃ hm he hR₀ hwide q hUV).1
  have hHD : H (Dd b U κ f) = H (Dd b V κ f) := by
    funext x
    change (hWDir S hM hR hD q x : ℂ) • Dd b U κ f x = (hWDir S hM hR hD q x : ℂ) • Dd b V κ f x
    by_cases h0 : hWDir S hM hR hD q x = 0
    · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · have hx := cutoff_bonds_tcube hM hR hD hM₃ q h0 (p := x) (by rw [dinf_self'' S]; omega)
      have hxp := cutoff_bonds_tcube hM hR hD hM₃ q h0 (dinf_add_unit x κ)
      have hxm := cutoff_bonds_tcube hM hR hD hM₃ q h0 (dinf_sub_unit x κ)
      rw [Dd_local_at b U V κ f x (hUV κ x hx hxp)
        (hUV κ (x - unit _ κ) hxm (by rw [sub_add_cancel]; exact hx))]
  change H (cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
      (H (Dd b U κ f))) =
    H (cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD V q)
      (H (Dd b V κ f)))
  rw [hHD]
  exact congrArg (fun K : Module.End ℂ (Fine → Mat) => H (K (H (Dd b V κ f)))) hK

/-- **The Hölder norms of the pieces of the terminal factor** at a configuration agreeing on `□̃⁵` with a frame
configuration, for a source supported in one block. -/
theorem terminal_hold (U V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (hLT : 10 < S.L ^ S.mT)
    {α C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (q : Cube)
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = V μ x)
    (hData : RetainedScalarWalkData S hM hR hme heM hD V α) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : scalarTransposeTerminalHolderCoeff S N (dsf0 S) α β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 ≤ K)
    (b : Bool) (κ : Fin 4) (z : Bp S) (f : Fine → Mat)
    (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → f x = 0)
    {A : ℝ} (hA : 0 ≤ A) (hfA : ∀ x, ‖f x‖ ≤ A) (p : Bp S) :
    holderNorm S.L (S.toDomSeq.sc p.1) U β
      (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) •
        (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
          (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q) (Dd b U κ f) x) ≤
      K * (S.L : ℝ) ^ S.toDomSeq.sc p.1 * Real.exp (-(dsf0 S * S.dF p.1 z.1)) * A := by
  classical
  rw [input_factor_eq hM hR hme heM hD U V hM₃ hm he hR₀ hwide q hUV b κ f]
  let H := hCDir (N := N) S hM hR hD q
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD V q)
  have hcut := determiningCutoff_holder (S := S) hData.region_size p hβ₀.le hβ₁.le
  have hRhs : 0 ≤ K * (S.L : ℝ) ^ S.toDomSeq.sc p.1 * Real.exp (-(dsf0 S * S.dF p.1 z.1)) * A := by positivity
  -- the piece vanishes unless the cube of `p` meets the support of the cutoff and the block of `z` is near `q`
  have hzero : (¬ ∃ x0, Blocks.dinf x0 p.1 < S.L ^ S.toDomSeq.sc p.1 ∧ hWDir S hM hR hD q x0 ≠ 0) ∨
      z ∉ ptsB hM hR q →
      (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • (H * G * H) (Dd b V κ f) x) =
        fun (_ : Unit) (_ : Fine) => (0 : Mat) := by
    intro h
    funext _ x
    rcases h with hex | hz
    · push_neg at hex
      by_cases hx : Blocks.dinf x p.1 < S.L ^ S.toDomSeq.sc p.1
      · have h0 := hex x hx
        have : (H * G * H) (Dd b V κ f) x = 0 := by
          change (hWDir S hM hR hD q x : ℂ) • (_ : Mat) = 0
          rw [h0, Complex.ofReal_zero, zero_smul]
        rw [this, smul_zero]
      · rw [hcut.supported x (not_lt.1 hx), Complex.ofReal_zero, zero_smul]
    · have h0 : H (Dd b V κ f) = 0 := cutoff_Dd_zero hM hR hD V b κ q z hz hf
      have : (H * G * H) (Dd b V κ f) = 0 := by
        change H (G (H (Dd b V κ f))) = 0
        rw [h0, map_zero, map_zero]
      rw [this, Pi.zero_apply, smul_zero]
  by_cases hpD : S.ef p.1 ∈ ΩD
  swap
  · have hz : (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • (H * G * H) (Dd b V κ f) x) =
        fun (_ : Unit) (_ : Fine) => (0 : Mat) :=
      piece_zero_off hM hR hme heM hD hwide q (scalarCubeOp hM hR hme heM hD V q) (H (Dd b V κ f)) hpD hcut.supported
    rw [hz]
    exact (holderNorm_zero_le U β).trans hRhs
  by_cases hex : ∃ x0, Blocks.dinf x0 p.1 < S.L ^ S.toDomSeq.sc p.1 ∧ hWDir S hM hR hD q x0 ≠ 0
  swap
  · rw [hzero (Or.inl hex)]
    exact (holderNorm_zero_le U β).trans hRhs
  by_cases hz : z ∈ ptsB hM hR q
  swap
  · rw [hzero (Or.inr hz)]
    exact (holderNorm_zero_le U β).trans hRhs
  obtain ⟨x0, hx0, h0⟩ := hex
  have hqD : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra h
    exact h0 (by simp [hWDir, Domains.hpu, h])
  have hy := mem_ptsQt_of_cutoff hM hR hD q hx0 h0
  obtain ⟨hW, -, F, hbond⟩ := hData.cubes q hqD
  rw [holderNorm_congr_near hLT (U := U) (V := V) p _
    (fun _ x hx => by simp [hcut.supported x hx])
    (fun μ x h1 h2 => hUV μ x (ball_tcube_of_cutoff hM hR hD hM₃ q hx0 h0 h1)
      (ball_tcube_of_cutoff hM hR hD hM₃ q hx0 h0 h2))]
  have h := scalar_dirichlet_transpose_terminal_holder hM hR hme heM hD V hM₃ hqD hC₁ hLip F hW hbond b κ
    hy ((mem_ptsB hM hR).1 hz) hpD (hData.fine_size p) hβ₀ hβ₁ hA f hf hfA (determiningCutoff p)
    (Z := 2 ^ 15 * (S.L : ℝ) ^ 2) (I := 1) (by positivity) zero_le_one
    (fun x hx => hcut.supported x (by exact_mod_cast hx)) hcut.norm_le
    (fun x x' hd => by
      rw [abs_sub_comm]
      have := hcut.modulus x x' (by exact_mod_cast hd)
      simpa only [aB] using this)
  refine h.trans ?_
  have hE : 0 ≤ (S.L : ℝ) ^ S.toDomSeq.sc p.1 * Real.exp (-(dsf0 S * S.dF p.1 z.1)) * A := by positivity
  calc scalarTransposeTerminalHolderCoeff S N (dsf0 S) α β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 *
        (S.L : ℝ) ^ S.toDomSeq.sc p.1 * Real.exp (-(dsf0 S * S.dF p.1 z.1)) * A
      = scalarTransposeTerminalHolderCoeff S N (dsf0 S) α β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 *
        ((S.L : ℝ) ^ S.toDomSeq.sc p.1 * Real.exp (-(dsf0 S * S.dF p.1 z.1)) * A) := by ring
    _ ≤ K * ((S.L : ℝ) ^ S.toDomSeq.sc p.1 * Real.exp (-(dsf0 S * S.dF p.1 z.1)) * A) :=
        mul_le_mul_of_nonneg_right hK hE
    _ = _ := by ring

end CoreLean.WalkLocal
