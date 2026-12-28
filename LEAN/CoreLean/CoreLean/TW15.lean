module

public import CoreLean.TW13
public import CoreLean.TW14

@[expose] public section

/-! # `lem:transposed-walks`(iii): the bound of a term of positive length

BALABAN_CORE.tex, proof of `lem:transposed-walks`(iii) (l. 10146–10166). For a reversed walk `□_n, …, □_1, □` of
positive length the term is `(-1)ⁿE'_{□_n}⋯E'_{□_1}(F_□Δ_𝐔f)` (`walkT_cons_eq`), with
`F_□Δ_𝐔f = Σ_{z near □}F_□Δ_𝐔f_z` (`sum_blockPiece`, `mu_zero`); the pieces have the profile of `mu_profile`, and
`[f]_z ≤ a₀a_z[s]_z` (`nrmB_le_divKind'`), so that `pos_generic` bounds the term by
`K_out(Bc')^m c'A₀L² Σ_z e^{-(ρ-λ)D_z/2}[s]_z`, `A₀ = 1 + B + 4C_vL²`, `ρ = 7δ_{sf}/8 - 3λ` (`pos_iii`).
* `Fop_lap_sum`, `pos_iii`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`F_□Δ_𝐔f` as the sum of the terms of the pieces of `f` near `□`.** -/
theorem Fop_lap_sum (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B)
    (q : Cube S hM hR) (hfq : CubeFrame hM hR hme heM hD U α q)
    (hK : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)))
    (f : Fine → Mat) (hf : piD (S.ef ⁻¹' ΩD) f = f) :
    Fop hme heM hD U q (Lap 1 U f) = ∑ z ∈ ptsB hM hR q, Fop hme heM hD U q (Lap 1 U (blockPiece f z)) := by
  classical
  have hlin : ∀ g : Fine → Mat, Lap 1 U g = LapM U g := fun _ => rfl
  conv_lhs => rw [← sum_blockPiece f, hlin, map_sum, map_sum]
  simp only [← hlin]
  refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
  exact mu_zero hme heM hD U hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond hB hCoef q hfq hK f hf z hz

/-- **The bound of a term of positive length of `lem:transposed-walks`(iii)** at a configuration with frames of the
cubes of the walk, a unit of the compressed local kernel of the first cube, and transports doubling at most the norms
on the blocks of the points of `𝐁` near the first cube. -/
theorem pos_iii (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U Vn : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (q qn : Cube S hM hR) (l m : List (Cube S hM hR)) (hl : l.reverse = qn :: m)
    (hfr : ∀ r ∈ m, CubeFrame hM hR hme heM hD U α r)
    (hUVn : ∀ μ x, x ∈ tcube S qn.1 (cubeC hM hR (q := qn)) 5 →
      x + unit _ μ ∈ tcube S qn.1 (cubeC hM hR (q := qn)) 5 → U μ x = Vn μ x)
    (hDatan : RetainedScalarWalkData S hM hR hme heM hD Vn α) (hVTn : ∀ y : Bp S, VectorBlockTransports S Vn y 2)
    (hfq : CubeFrame hM hR hme heM hD U α q)
    (hK1 : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)))
    (hW : ∀ z ∈ ptsB hM hR q, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1, ∀ Z : Mat,
      ‖Ad (Wf S U z.1 x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U z.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {B K c : ℝ} (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hK0 : 0 ≤ K)
    (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    {ρ ε : ℝ} (hεdef : ε = Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hρdef : ρ = 7 / 8 * dsf0 S - 3 * ε)
    (hρε : 0 < ρ - ε) (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((ρ - ε) / 2 * S.dF x.1 z.1)) ≤ c)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (hs : piD (S.ef ⁻¹' ΩD) s.2.1 = s.2.1) (y : Bp S) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR q,
      WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (m ++ [q]) y z (Dω z)) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
        scalarDirichletWalkTLinear hM hR hme heM hD U q l (Lap 1 U s.2.1),
        (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
        (B * c) ^ m.length * (c * ((1 + B + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) *
          (S.L : ℝ) ^ 2)) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-((ρ - ε) / 2 * Dω z)) * (divKind (N := N) (S := S) β).blk U s z := by
  have hds := dsf0_pos S
  have hε : 0 ≤ ε := hεdef ▸ div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have ha0 := SequenceAverages.a0_pos S
  have hρδ : ρ ≤ dsf0 S := by rw [hρdef]; linarith
  have hcv := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
  have hA₀ : 0 ≤ 1 + B + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2) := by positivity
  rw [walkT_cons_eq hM hR hme heM hD U q qn l m hl]
  change (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
      ((-1 : ℂ) ^ l.length) • scalarDirichletTransposeFactor hM hR hme heM hD U qn
        (WalksG.applyE (fun r w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) m
          (Fop hme heM hD U q (Lap 1 U s.2.1))),
      (0 : Form1 N (SequenceAverages.N0 S))) y ≤ _
  rw [Fop_lap_sum hme heM hD U hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond hB hCoef q hfq hK1 s.2.1 hs]
  have hρ0 : ρ + ε = 7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) := by
    rw [hρdef, ← hεdef]; ring
  have hP := pos_generic hM hR hme heM hD hLT hRM3 U Vn hM₃ hm he hR₀ Fact.out
    hC₁ hLip hC₂ hSecond q qn m hfr hUVn hDatan hVTn hβ₀ hβ₁ hB hCoef hK0 hK
    hεdef hρε hρδ hsum ((-1 : ℂ) ^ l.length)
    (fun z => Fop hme heM hD U q (Lap 1 U (blockPiece s.2.1 z))) hA₀
    (fun z => SequenceAverages.a0 S * (divKind (N := N) (S := S) β).blk U s z)
    (fun z => mul_nonneg ha0.le (divKind_blk_nonneg β U s z))
    (fun z hz => (mu_profile hme heM hD U hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond hB hCoef q hfq hK1 s.2.1 hs z hz
      (hW z hz) hρ0).1)
    (fun z hz p hp => by
      refine ((mu_profile hme heM hD U hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond hB hCoef q hfq hK1 s.2.1 hs z hz
        (hW z hz) hρ0).2 p hp).trans (mul_le_mul_of_nonneg_left ?_ hA₀)
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h := nrmB_le_divKind' β U s z
      calc nrmB S s.2.1 z ≤ SequenceAverages.a0 S * aB S z * (divKind (N := N) (S := S) β).blk U s z := h
        _ = aB S z * (SequenceAverages.a0 S * (divKind (N := N) (S := S) β).blk U s z) := by ring)
    y Dω hDω
  refine hP.trans (le_of_eq ?_)
  have hn : ‖(-1 : ℂ) ^ l.length‖ = 1 := by rw [norm_pow, norm_neg, norm_one, one_pow]
  rw [hn, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  field_simp

end CoreLean.WalkFamilies
