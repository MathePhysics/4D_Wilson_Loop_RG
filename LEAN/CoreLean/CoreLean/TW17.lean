module

public import CoreLean.TW9
public import CoreLean.TW13
public import CoreLean.TW14
public import CoreLean.TW16

@[expose] public section

/-! # `lem:transposed-walks`(iii): the bound of a term of length `0`

BALABAN_CORE.tex, proof of `lem:transposed-walks`(iii), the operator (e) (l. 10151). The term of the walk `(□)` is
`F_□Δ_𝐔f = h_□²f + E'_□f - F_□(a₀²Q'^*𝖺Q'f)` (`walkT_nil_eq`, `first_identity`). By subadditivity
(`divKind_psi_add_le`, `divKind_psi_sub_le`) its block norm at `y` is at most the sum of: `(2 + 8C_h)[s]_y`
(`hsq_divKind`); `K_outL Σ_{p near □}e^{-(δ_{sf} - λ)d(y, p)}[s]_p` (`output_stage`, `[f]_p ≤ a₀a_p[s]_p`,
`a_p ≤ La_ye^{λd(y, p)}`); and `4Z_tL Σ_p e^{-(7δ_{sf}/8 - λ)d(y, p)}[s]_p` (`terminal_stage_id`,
`[a₀²Q'^*𝖺Q'f]_p ≤ 4a_p^{-2}[f]_p`, `a_y ≤ La_pe^{λd(p, y)}`) (`len0_iii`).
* `Cop_nrmB_le`, `len0_iii`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit hD in
/-- **The constraint term at a point** whose block has transports doubling at most the norms:
`[a₀²Q'^*𝖺Q'f]_p ≤ 4a_p^{-2}[f]_p`. -/
lemma Cop_nrmB_le (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) (p : Bp S)
    (hW : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1, ∀ Z : Mat,
      ‖Ad (Wf S U p.1 x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U p.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    nrmB S (Cop U f) p ≤ 4 * (aB S p ^ 2)⁻¹ * nrmB S f p := by
  classical
  have hsum : Cop U f = ∑ z : Bp S, Cop U (blockPiece f z) := by
    conv_lhs => rw [← sum_blockPiece f]
    rw [map_sum]
  rw [hsum]
  refine (nrmB_sum_le _ _ p).trans ?_
  rw [Finset.sum_eq_single p (fun z _ hz => Cop_piece_ne U f (Ne.symm hz)) (fun h => absurd (Finset.mem_univ p) h)]
  exact (Cop_piece U f p hW).2

/-- **The bound of the term of length `0` of `lem:transposed-walks`(iii).** -/
theorem len0_iii (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U Vq : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (q : Cube S hM hR)
    (hUVq : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = Vq μ x)
    (hDataq : RetainedScalarWalkData S hM hR hme heM hD Vq α) (hVTq : ∀ y : Bp S, VectorBlockTransports S Vq y 2)
    (hK1 : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)))
    (hW : ∀ z ∈ ptsB hM hR q, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1, ∀ Z : Mat,
      ‖Ad (Wf S U z.1 x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U z.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {B K Kt : ℝ} (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hK0 : 0 ≤ K)
    (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    (hKt0 : 0 ≤ Kt)
    (hKt : scalarTransposeTerminalHolderCoeffId S N (dsf0 S) α β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 ≤ Kt)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (hs : piD (S.ef ⁻¹' ΩD) s.2.1 = s.2.1) (y : Bp S) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
        scalarDirichletWalkTLinear hM hR hme heM hD U q [] (Lap 1 U s.2.1),
        (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      (2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) * (divKind (N := N) (S := S) β).blk U s y +
      ((B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) * S.L +
        4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
          (Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
            257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
              Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))))) * S.L) *
        ∑ p ∈ ptsB hM hR q, Real.exp (-((7 / 8 * dsf0 S -
          Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * S.dF y.1 p.1)) *
          (divKind (N := N) (S := S) β).blk U s p := by
  classical
  have hwide : SFBounds.WideDom S (S.ef ⁻¹' ΩD) := Fact.out
  have hds := dsf0_pos S
  have ha0 := SequenceAverages.a0_pos S
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hlam]
  have hlam0 : 0 ≤ lam := hlam ▸ div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  set f := s.2.1 with hf
  have hfq : CubeFrame hM hR hme heM hD U α q := ⟨Vq, hUVq, fun r hr => by
    obtain ⟨-, -, F, -⟩ := hDataq.cubes r hr
    exact ⟨F⟩⟩
  -- the term
  have hT : scalarDirichletWalkTLinear hM hR hme heM hD U q [] (Lap 1 U f) =
      (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f) +
        scalarDirichletTransposeFactor hM hR hme heM hD U q f) - Fop hme heM hD U q (Cop U f) := by
    rw [walkT_nil_eq hM hR hme heM hD]
    exact first_identity hme heM hD U q hK1 f hs
  rw [hT]
  refine (divKind_psi_sub_le β U _ _ y).trans ?_
  have hsplit := divKind_psi_add_le β U (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q f))
    (scalarDirichletTransposeFactor hM hR hme heM hD U q f) y
  -- (a) the term `h_□²f`
  have hA := hsq_divKind hD hRM3 U q hβ₀.le hβ₁.le s y
  -- the comparison of the sums
  have hcmp : ∀ p : Bp S, ∀ r : ℝ,
      (SequenceAverages.a0 S * aB S y)⁻¹ * (Real.exp (-(r * S.dF y.1 p.1)) * nrmB S f p) ≤
        S.L * (Real.exp (-((r - lam) * S.dF y.1 p.1)) * (divKind (N := N) (S := S) β).blk U s p) := by
    intro p r
    have h1 := nrmB_le_divKind' β U s p
    have h2 := (pow_sc_le_dF S y.1 p.1).1
    rw [← hlam] at h2
    have hb := divKind_blk_nonneg β U s p
    have haB := aB_pos S y
    have he : Real.exp (-(r * S.dF y.1 p.1)) * Real.exp (lam * S.dF y.1 p.1) =
        Real.exp (-((r - lam) * S.dF y.1 p.1)) := by rw [← Real.exp_add]; ring_nf
    have hpy : aB S p ≤ S.L * aB S y * Real.exp (lam * S.dF y.1 p.1) := h2
    calc (SequenceAverages.a0 S * aB S y)⁻¹ * (Real.exp (-(r * S.dF y.1 p.1)) * nrmB S f p)
        ≤ (SequenceAverages.a0 S * aB S y)⁻¹ * (Real.exp (-(r * S.dF y.1 p.1)) *
            (SequenceAverages.a0 S * aB S p * (divKind (N := N) (S := S) β).blk U s p)) := by gcongr
      _ ≤ (SequenceAverages.a0 S * aB S y)⁻¹ * (Real.exp (-(r * S.dF y.1 p.1)) *
            (SequenceAverages.a0 S * (S.L * aB S y * Real.exp (lam * S.dF y.1 p.1)) *
              (divKind (N := N) (S := S) β).blk U s p)) := by gcongr
      _ = S.L * ((Real.exp (-(r * S.dF y.1 p.1)) * Real.exp (lam * S.dF y.1 p.1)) *
            (divKind (N := N) (S := S) β).blk U s p) := by field_simp
      _ = _ := by rw [he]
  -- (b) the transposed factor
  have hB' : (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
      scalarDirichletTransposeFactor hM hR hme heM hD U q f, (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) * S.L *
        ∑ p ∈ ptsB hM hR q, Real.exp (-((7 / 8 * dsf0 S - lam) * S.dF y.1 p.1)) *
          (divKind (N := N) (S := S) β).blk U s p := by
    have hout := output_stage hM hR hme heM hD hLT hRM3 U Vq hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond q
      hUVq hDataq hVTq hβ₀ hβ₁ hB hCoef hK0 hK (1 : ℂ) (Finset.univ : Finset Unit) (fun _ => f) y
    rw [norm_one, one_mul, Finset.univ_unique, Finset.sum_singleton] at hout
    have hE1 : scalarDirichletTransposeFactor hM hR hme heM hD U q f =
        (1 : ℂ) • scalarDirichletTransposeFactor hM hR hme heM hD U q f := (one_smul _ _).symm
    rw [hE1]
    refine hout.trans ?_
    have hKout : 0 ≤ B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B) := by
      have := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
      positivity
    rw [Finset.sum_singleton, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have h1 := hcmp p (dsf0 S)
    have hexp : Real.exp (-((dsf0 S - lam) * S.dF y.1 p.1)) ≤ Real.exp (-((7 / 8 * dsf0 S - lam) * S.dF y.1 p.1)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (S.dF_nonneg _ _)))
    have hb := divKind_blk_nonneg β U s p
    calc (SequenceAverages.a0 S * aB S y)⁻¹ *
          (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
          (Real.exp (-(dsf0 S * S.dF y.1 p.1)) * nrmB S f p)
        = (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
          ((SequenceAverages.a0 S * aB S y)⁻¹ * (Real.exp (-(dsf0 S * S.dF y.1 p.1)) * nrmB S f p)) := by ring
      _ ≤ (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
          (S.L * (Real.exp (-((dsf0 S - lam) * S.dF y.1 p.1)) * (divKind (N := N) (S := S) β).blk U s p)) :=
          mul_le_mul_of_nonneg_left h1 hKout
      _ ≤ (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
          (S.L * (Real.exp (-((7 / 8 * dsf0 S - lam) * S.dF y.1 p.1)) *
            (divKind (N := N) (S := S) β).blk U s p)) := by gcongr
      _ = _ := by ring
  -- (c) the constraint term
  set Zt := max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
      Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
      (Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
        257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)))) with hZt
  have hZt0 : 0 ≤ Zt := by
    have e7 := (Real.exp_pos (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
    have h1 : 0 ≤ max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
        Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_max_left _ _) (by positivity)) (by positivity)) e7
    have h2 : 0 ≤ Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) :=
      mul_nonneg (mul_nonneg hKt0 (by positivity)) e7
    exact add_nonneg h1 (mul_nonneg (by positivity) (add_nonneg h2 (mul_nonneg (by norm_num) h1)))
  have hC' : (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
      Fop hme heM hD U q (Cop U f), (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      4 * Zt * S.L * ∑ p ∈ ptsB hM hR q, Real.exp (-((7 / 8 * dsf0 S - lam) * S.dF y.1 p.1)) *
        (divKind (N := N) (S := S) β).blk U s p := by
    have hz := terminal_stage_id hM hR hme heM hD hLT hRM3 U Vq hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond q
      hUVq hDataq hVTq hβ₀ hβ₁ hKt0 hKt (1 : ℂ) (Cop U f) y
    dsimp only at hz
    rw [norm_one, one_mul, ← hZt] at hz
    have hF1 : Fop hme heM hD U q (Cop U f) = (1 : ℂ) • Fop hme heM hD U q (Cop U f) := (one_smul _ _).symm
    rw [hF1]
    refine hz.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hk := Cop_nrmB_le U f p (hW p hp)
    have h1 := nrmB_le_divKind' β U s p
    have h2 := (pow_sc_le_dF S p.1 y.1).1
    rw [← hlam, S.dF_comm p.1 y.1] at h2
    have hb := divKind_blk_nonneg β U s p
    have hap := aB_pos S p
    have hay := aB_pos S y
    have hf0 := nrmB_nonneg f p
    have hyp : aB S y ≤ S.L * aB S p * Real.exp (lam * S.dF y.1 p.1) := h2
    have he : Real.exp (lam * S.dF y.1 p.1) * Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 p.1)) =
        Real.exp (-((7 / 8 * dsf0 S - lam) * S.dF y.1 p.1)) := by rw [← Real.exp_add]; ring_nf
    have hn : nrmB S (Cop U f) p ≤ 4 * SequenceAverages.a0 S * (aB S p)⁻¹ *
        (divKind (N := N) (S := S) β).blk U s p := by
      refine hk.trans ?_
      calc 4 * (aB S p ^ 2)⁻¹ * nrmB S f p
          ≤ 4 * (aB S p ^ 2)⁻¹ * (SequenceAverages.a0 S * aB S p * (divKind (N := N) (S := S) β).blk U s p) := by
            gcongr
        _ = 4 * SequenceAverages.a0 S * (aB S p)⁻¹ * (divKind (N := N) (S := S) β).blk U s p := by
            field_simp
    have hr0 : 0 ≤ 4 * SequenceAverages.a0 S * (aB S p)⁻¹ * (divKind (N := N) (S := S) β).blk U s p :=
      mul_nonneg (by positivity) hb
    have hn0 := nrmB_nonneg (Cop U f) p
    calc (SequenceAverages.a0 S)⁻¹ * aB S y * Zt * (Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 p.1)) * nrmB S (Cop U f) p)
        ≤ (SequenceAverages.a0 S)⁻¹ * (S.L * aB S p * Real.exp (lam * S.dF y.1 p.1)) * Zt *
          (Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 p.1)) *
            (4 * SequenceAverages.a0 S * (aB S p)⁻¹ * (divKind (N := N) (S := S) β).blk U s p)) := by
          gcongr
      _ = 4 * Zt * S.L * ((Real.exp (lam * S.dF y.1 p.1) * Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 p.1))) *
          (divKind (N := N) (S := S) β).blk U s p) := by field_simp
      _ = _ := by rw [he]
  -- the sum of the three bounds
  have hS0 : 0 ≤ ∑ p ∈ ptsB hM hR q, Real.exp (-((7 / 8 * dsf0 S - lam) * S.dF y.1 p.1)) *
      (divKind (N := N) (S := S) β).blk U s p :=
    Finset.sum_nonneg fun p _ => mul_nonneg (Real.exp_pos _).le (divKind_blk_nonneg β U s p)
  have hfin := add_le_add (hsplit.trans (add_le_add hA hB')) hC'
  refine hfin.trans (le_of_eq ?_)
  ring

end CoreLean.WalkFamilies
