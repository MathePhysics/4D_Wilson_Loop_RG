module

public import CoreLean.WalkTA2
public import CoreLean.WalkTA5
public import Mathlib.Tactic.Monotonicity.Lemmas

@[expose] public section

/-! # The output of a transposed walk at a configuration with a frame of the output cube

BALABAN_CORE.tex, l. 9826. The source in divergence form `(0, G'^T_ωD^*k, 0)` has the block norm
`(a₀a_j)^{-1}(‖ψ‖_{∞,Δ̃(y)} + [ψ]_{β;y})` (`divKind_zero_psi_zero_le`), so we need, at the configuration `U` of the
quadruple, the values of `ψ` near `y` and the Hölder norms of the pieces `ζ_pψ`. The output factor is the transposed
factor `E'_{□_n}` of the last cube of the walk (the first of the reversed walk), or, for a walk of length `0`, the
factor `h_{□₀}G'_{□₀}h_{□₀}D^*`. Both read the configuration on the bonds of the cube `□̃⁵` only, and the Hölder norm
of a piece `ζ_pψ` reads it on the bonds near `p` only (`holderNorm_congr_near`); so at a configuration `V` agreeing
with `U` on `□̃⁵` and carrying the frames of all the cubes, the bounds of `scalar_dirichlet_transpose_factor_sup`,
`scalar_dirichlet_transpose_factor_holder_blocks` and `scalar_dirichlet_transpose_terminal_holder` transfer to `U`. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox CompressedInverse
  Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The Hölder norm of a piece supported near `p` at the scale of `p`** reads the configuration on the bonds within
`2L^{j(p)}` of `p` only: the pairs of its terms with a nonzero value lie there, and so do the shortest paths between
them (`shortest_in_cube`). -/
lemma holderNorm_congr_near (hLT : 10 < S.L ^ S.mT) {U V : Config N (SequenceAverages.N0 S)} (p : Bp S) {β : ℝ}
    {ι : Type*} (F : ι → Fine → Mat)
    (hF : ∀ i x, S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1 → F i x = 0)
    (hUV : ∀ μ x, Blocks.dinf x p.1 ≤ 2 * S.L ^ S.toDomSeq.sc p.1 →
      Blocks.dinf (x + unit _ μ) p.1 ≤ 2 * S.L ^ S.toDomSeq.sc p.1 → U μ x = V μ x) :
    holderNorm S.L (S.toDomSeq.sc p.1) U β F = holderNorm S.L (S.toDomSeq.sc p.1) V β F := by
  set j := S.toDomSeq.sc p.1 with hj
  unfold holderNorm
  refine congrArg sSup (Set.ext fun t => ?_)
  simp only [holderTerms, Set.mem_setOf_eq]
  refine exists_congr fun i => exists_congr fun x => exists_congr fun x' => exists_congr fun γ => ?_
  refine and_congr_right fun _ => and_congr_right fun hd => and_congr_right fun hγ => ?_
  by_cases h0 : F i x' = 0
  · rw [h0]
    simp only [Ad, mul_zero, zero_mul]
  · have hx' : Blocks.dinf x' p.1 < S.L ^ j := by
      by_contra h
      exact h0 (hF i x' (not_lt.1 h))
    have hxx' : Blocks.dinf x x' ≤ Blocks.d1 x x' := Blocks.dinf_le_d1 x x'
    have hx : Blocks.dinf x p.1 ≤ 2 * S.L ^ j := by
      have := Blocks.dinf_triangle x x' p.1
      omega
    have hn : 2 * (2 * (2 * S.L ^ j) + Blocks.d1 x x') < SequenceAverages.N0 S := by
      have h3 : S.L ^ j ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos (Blocks.DomSeq.sc_le _ _)
      have h4 : 10 * S.L ^ S.k < S.L ^ S.mT * S.L ^ S.k := Nat.mul_lt_mul_of_pos_right hLT (pow_pos S.Lpos _)
      rw [← pow_add] at h4
      have h5 : 2 * (2 * (2 * S.L ^ j) + Blocks.d1 x x') < 2 * S.L ^ (S.mT + S.k) := by omega
      exact lt_of_lt_of_eq h5 (SequenceAverages.N0_eq S).symm
    have hb := shortest_in_cube hγ (r := 2 * S.L ^ j) hx (by omega) hn
    have hhol : U.hol γ = V.hol γ := by
      unfold Config.hol
      congr 1
      refine List.map_congr_left fun b hbγ => ?_
      obtain ⟨h1, h2⟩ := hb b hbγ
      rcases b with ⟨z, μ, s⟩
      simp only [Bond.plus] at h1 h2
      cases s
      · simp only [Bool.false_eq_true, ite_false] at h2
        show (U μ (z - unit _ μ))⁻¹ = (V μ (z - unit _ μ))⁻¹
        rw [hUV μ (z - unit _ μ) h2 (by rw [sub_add_cancel]; exact h1)]
      · simp only [ite_true] at h2
        show U μ z = V μ z
        exact hUV μ z h1 h2
    rw [hhol]

/-- The Hölder norm of the zero family vanishes. -/
lemma holderNorm_zero_le {L j : ℕ} (U : Config N (SequenceAverages.N0 S)) (β : ℝ) {ι : Type*} :
    holderNorm L j U β (fun (_ : ι) (_ : Fine) => (0 : Mat)) ≤ 0 :=
  Real.sSup_nonpos (by
    rintro t ⟨i, x, x', γ, -, -, -, rfl⟩
    simp only [Ad, mul_zero, zero_mul, sub_zero, norm_zero, le_refl])

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

/-- A point within `L^{j(p)}` of a site where the cutoff of `□` does not vanish is a point of `ptsQt □`. -/
lemma mem_ptsQt_of_cutoff (r : Cube) {p : Bp S} {x : Fine}
    (hx : Blocks.dinf x p.1 < S.L ^ S.toDomSeq.sc p.1) (h0 : hWDir S hM hR hD r x ≠ 0) :
    p.1 ∈ ptsQt hM hR (q := r) := by
  classical
  refine Finset.mem_filter.2 ⟨p.2, x, by exact_mod_cast hx, x, by rw [dinf_self'' S]; omega,
    dir_cutoff_ne_zero hM hR hD h0⟩

/-- The sites within `2L^{j(p)}` of a point `p` whose cube meets the support of the cutoff of `□` lie in `□̃⁵`. -/
lemma ball_tcube_of_cutoff (hM₃ : 3 ≤ S.mM) (r : Cube) {p : Bp S} {x0 : Fine}
    (hx0 : Blocks.dinf x0 p.1 < S.L ^ S.toDomSeq.sc p.1) (h0 : hWDir S hM hR hD r x0 ≠ 0) {w : Fine}
    (hw : Blocks.dinf w p.1 ≤ 2 * S.L ^ S.toDomSeq.sc p.1) : w ∈ tcube S r.1 (cubeC hM hR (q := r)) 5 := by
  have hqD : (toDomainsDirichlet S hM hR hD).InD r := by
    by_contra h
    exact h0 (by simp [hWDir, Domains.hpu, h])
  have hqt := inD_of_inDdir S hM hR hD hqD
  have hh := dir_cutoff_ne_zero hM hR hD h0
  have hpow : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc p.1 := by positivity
  have hd := near_of_close hM hR hqt hM₃ (y' := p.1) (x2 := x0) (x' := x0)
    (by have : (Blocks.dinf x0 p.1 : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc p.1 := by exact_mod_cast hx0
        linarith) (by rw [dinf_self'' S]; omega) hh (p := w)
    (by have : (Blocks.dinf w p.1 : ℝ) ≤ 2 * (S.L : ℝ) ^ (S.toDomSeq).sc p.1 := by exact_mod_cast hw
        linarith)
  change dist (S.ef w) (cubeC hM hR (q := r)) ≤ ((5 : ℕ) + 1 : ℝ) * sM S r.1
  have := sM_pos (S := S) r.1
  push_cast
  linarith

/-- **The piece of `h_□G'_□g` at a block off a wide `Ω_D` vanishes**: the scale of the block is zero, so that the cutoff
of the block lives at its point, and `G'_□` has its values in the functions which vanish off `Ω_D`. -/
lemma piece_zero_off (hwide : WideDom S (S.ef ⁻¹' ΩD)) (q : Cube) (T : Module.End ℂ (Fine → Mat)) (g : Fine → Mat)
    {p : Bp S} (hp : S.ef p.1 ∉ ΩD) {ζ : Fine → ℝ}
    (hζ : ∀ x, S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1 → ζ x = 0) :
    (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
      (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) T) g x) =
      fun (_ : Unit) (_ : Fine) => (0 : Mat) := by
  classical
  funext _ x
  have hsc : S.toDomSeq.sc p.1 = 0 := by
    by_contra h
    refine hp ((hwide.hwide p.1 ?_).1)
    rw [← S.mem_toDomSeq_Ω]
    exact (S.toDomSeq.mem_iff p.1 1).2 (by omega)
  by_cases hx : S.ef x ∈ ΩD
  · have hne : 1 ≤ Blocks.dinf x p.1 := by
      by_contra h
      exact hp (eq_of_dinf_zero S (by omega : Blocks.dinf x p.1 = 0) ▸ hx)
    rw [hζ x (by rw [hsc, pow_zero]; exact hne), Complex.ofReal_zero, zero_smul]
  · have h0 : cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) T g x = 0 := by
      rw [← P_cinv (piD_idem (N := N) _) g, piD_apply]
      refine ite_eq_right fun h => hx ?_
      by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
      · have hC : scalarCubeDir (S := S) hM hR hme heM hD q =
          S.ef ⁻¹' ΩD ∩ cubeDir hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) := dite_eq_left hq
        exact (hC ▸ h).1
      · have hC : scalarCubeDir (S := S) hM hR hme heM hD q = ∅ := dite_eq_right hq
        exact absurd (hC ▸ h) (Set.notMem_empty x)
    change ((ζ x : ℝ) : ℂ) • ((hWDir S hM hR hD q x : ℂ) • cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) T g x) = 0
    rw [h0, smul_zero, smul_zero]

variable [NeZero N]

/-- **The values of the output transposed factor near `y`** at a configuration agreeing on `□̃⁵` with a frame
configuration. -/
theorem output_factor_val (U V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (r : Cube)
    (hUV : ∀ μ x, x ∈ tcube S r.1 (cubeC hM hR (q := r)) 5 →
      x + unit _ μ ∈ tcube S r.1 (cubeC hM hR (q := r)) 5 → U μ x = V μ x)
    (hData : RetainedScalarWalkData S hM hR hme heM hD V α) {B : ℝ} (hB : 0 ≤ B)
    (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B)
    (w : Fine → Mat) (y : Bp S) (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) :
    ‖scalarDirichletTransposeFactor hM hR hme heM hD U r w x‖ ≤
      B * ∑ z ∈ ptsB hM hR r, Real.exp (-(dsf0 S * S.dF y.1 z.1)) * nrmB S w z := by
  classical
  rw [transpose_factor_local hM hR hme heM hD U V hM₃ hm he hR₀ hwide r hUV]
  let E := scalarDirichletTransposeFactor hM hR hme heM hD V r
  have hRhs : 0 ≤ B * ∑ z ∈ ptsB hM hR r, Real.exp (-(dsf0 S * S.dF y.1 z.1)) * nrmB S w z :=
    mul_nonneg hB (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
  by_cases h0 : hWDir S hM hR hD r x = 0
  · have : E w x = 0 := by
      change (hWDir S hM hR hD r x : ℂ) • (_ : Mat) = 0
      rw [h0, Complex.ofReal_zero, zero_smul]
    rw [this, norm_zero]
    exact hRhs
  have hqD : (toDomainsDirichlet S hM hR hD).InD r := by
    by_contra h
    exact h0 (by simp [hWDir, Domains.hpu, h])
  have hy := mem_ptsQt_of_cutoff hM hR hD r hx h0
  obtain ⟨-, -, F, -⟩ := hData.cubes r hqD
  have hkill (z : Bp S) (hz : z ∉ ptsB hM hR r) : E (blkPart S.toDomSeq z.1 w) = 0 :=
    scalar_dirichlet_transpose_factor_zero_of_source hM hR hme heM hD V r z hz _ (blkPart_supp S.toDomSeq z.2 w)
  have hx₂ : (Blocks.dinf x y.1 : ℝ) < 2 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by
    have : (Blocks.dinf x y.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast hx
    linarith only [this, show (0 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 by positivity]
  change ‖E w x‖ ≤ _
  rw [apply_of_supported_blocks E w (ptsB hM hR r) hkill, Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  have hbd (p : Fine) : ‖blkPart S.toDomSeq z.1 w p‖ ≤ nrmB S w z :=
    (norm_blkPart_le S z w p).trans (blkPart_nrmB_le S z w)
  have h := scalar_dirichlet_transpose_factor_sup hM hR hme heM hD V hM₃ hqD hC₁ hLip hC₂ hSecond F
    hy ((mem_ptsB hM hR).1 hz) hx₂ (blkPart S.toDomSeq z.1 w) (blkPart_supp S.toDomSeq z.2 w)
    (nrmB_nonneg _ _) hbd
  exact (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (Real.exp_pos _).le)
    (nrmB_nonneg _ _))).trans_eq (by ring)

/-- **The Hölder norms of the pieces of the output transposed factor** at a configuration agreeing on `□̃⁵` with a
frame configuration. -/
theorem output_factor_hold (U V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (hLT : 10 < S.L ^ S.mT)
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (r : Cube)
    (hUV : ∀ μ x, x ∈ tcube S r.1 (cubeC hM hR (q := r)) 5 →
      x + unit _ μ ∈ tcube S r.1 (cubeC hM hR (q := r)) 5 → U μ x = V μ x)
    (hData : RetainedScalarWalkData S hM hR hme heM hD V α) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    (w : Fine → Mat) (p : Bp S) :
    holderNorm S.L (S.toDomSeq.sc p.1) U β
      (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • scalarDirichletTransposeFactor hM hR hme heM hD U r w x) ≤
      K * ∑ z ∈ ptsB hM hR r, Real.exp (-(dsf0 S * S.dF p.1 z.1)) * nrmB S w z := by
  classical
  rw [transpose_factor_local hM hR hme heM hD U V hM₃ hm he hR₀ hwide r hUV]
  let E := scalarDirichletTransposeFactor hM hR hme heM hD V r
  have hcut := determiningCutoff_holder (S := S) hData.region_size p hβ₀.le hβ₁.le
  have hR0 : 0 ≤ K * ∑ z ∈ ptsB hM hR r, Real.exp (-(dsf0 S * S.dF p.1 z.1)) * nrmB S w z :=
    mul_nonneg hK0 (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
  by_cases hpD : S.ef p.1 ∈ ΩD
  swap
  · let K' : Module.End ℂ (Fine → Mat) := WalksG.Kp (DeltaS S.toDomSeq V (Wf S V)) (hCDir (N := N) S hM hR hD r)
    have hz : (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • E w x) =
        fun (_ : Unit) (_ : Fine) => (0 : Mat) :=
      piece_zero_off hM hR hme heM hD hwide r (scalarCubeOp hM hR hme heM hD V r) (K' (piD (S.ef ⁻¹' ΩD) w)) hpD
        hcut.supported
    rw [hz]
    exact (holderNorm_zero_le U β).trans hR0
  by_cases hex : ∃ x0, Blocks.dinf x0 p.1 < S.L ^ S.toDomSeq.sc p.1 ∧ hWDir S hM hR hD r x0 ≠ 0
  · obtain ⟨x0, hx0, h0⟩ := hex
    have hqD : (toDomainsDirichlet S hM hR hD).InD r := by
      by_contra h
      exact h0 (by simp [hWDir, Domains.hpu, h])
    have hy := mem_ptsQt_of_cutoff hM hR hD r hx0 h0
    obtain ⟨hW, -, F, hbond⟩ := hData.cubes r hqD
    rw [holderNorm_congr_near hLT (U := U) (V := V) p _
      (fun _ x hx => by simp [hcut.supported x hx])
      (fun μ x h1 h2 => hUV μ x (ball_tcube_of_cutoff hM hR hD hM₃ r hx0 h0 h1)
        (ball_tcube_of_cutoff hM hR hD hM₃ r hx0 h0 h2))]
    refine (scalar_dirichlet_transpose_factor_holder_blocks hM hR hme heM hD V hM₃ hqD hC₁ hLip hC₂ hSecond F hW
      hbond p hy hpD (hData.fine_size p) hβ₀ hβ₁ w (determiningCutoff p)
      (Z := 2 ^ 15 * (S.L : ℝ) ^ 2) (I := 1) (by positivity) zero_le_one
      (fun x hx => hcut.supported x (by exact_mod_cast hx)) hcut.norm_le
      (fun x x' hd => by
        rw [abs_sub_comm]
        have := hcut.modulus x x' (by exact_mod_cast hd)
        simpa only [aB] using this)).trans ?_
    exact mul_le_mul_of_nonneg_right hK
      (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
  · push_neg at hex
    have hz : (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • E w x) =
        fun (_ : Unit) (_ : Fine) => (0 : Mat) := by
      funext _ x
      by_cases hx : Blocks.dinf x p.1 < S.L ^ S.toDomSeq.sc p.1
      · have h0 := hex x hx
        have : E w x = 0 := by
          change (hWDir S hM hR hD r x : ℂ) • (_ : Mat) = 0
          rw [h0, Complex.ofReal_zero, zero_smul]
        rw [this, smul_zero]
      · rw [hcut.supported x (not_lt.1 hx), Complex.ofReal_zero, zero_smul]
    rw [hz]
    exact (holderNorm_zero_le U β).trans
      (mul_nonneg hK0 (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)))

end CoreLean.WalkLocal
